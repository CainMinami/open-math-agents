"""Put the group's chain of merges on main with GitHub's REST Git calls, for the group leader (tools/rest_merge.sh), while Git
pushes are refused.

  api_land.py <git dir> <main> <tip> <seconds> <switch file>
      <main>..<tip>: the merges that tools/git_merge.sh built and checked here for a push, each with the main before it and a
      reviewed head as its parents and one proof file as its change.
Each tree and each commit is made again on GitHub from what it already has (main's tree and the heads' files), a commit with the
same words, names and dates, so with the SAME id: any other id ends it. Then one update of main to <tip>, never forced,
right after main was read again as <main>. The commits that land are the ones a push would have landed, so nothing after the
push changes.
Prints one line, "<word>[<tab><commit>]":
  landed   main was updated to <tip>
  moved    main is another one, nothing of ours is on it
  lost     the update has no answer: only a read of main tells
  refused  GitHub does not take this commit (or its tree), main was not asked to change
  unsent   not done in the time, or no answer: main was not asked to change
  limit    a limit of GitHub's, or ("hour") this hour's calls are made: main was not asked to change. A group starts only when
           its calls fit in OMA_API_LAND_HOUR (440); with the calls asked again and the merges one by one, OMA_CONTENT_HOUR (480)
  stop     another id than ours, or an unexpected refusal: not again in this job until a person renews the switch
           ("access": with .github/merger-api-trees on, GitHub refused the token, 401 or 403)

.github/merger-api-trees, beside the switch file: "on <expiry> <2 to 12>" (absent, past or anything else: off, a call for each
tree). With it one call makes the trees of that many merges: GitHub's "Create a tree" takes nested entries, a tree and the paths
that change in it, so the call makes a tree of trees ("m00", "m01", ...: main's tree, each with the files so far). Its id, worked
out here first, is right only when every tree in it is the one built here. That tree of trees is in no commit. 36 merges: 6
calls for the trees instead of 36. Each merge still has its own commit, and its own call for it. The first such call goes alone.
What GitHub may answer to it, and then (the file OMA_API_TREES_NOTE keeps "no more such calls until that line is changed",
for this job: a new one starts without that file, and without the two below):
  404, 422, another id     a plain no to this form: kept, and these trees are made one by one, if the hour has the calls
  a limit, 401, 403        kept; no other call that creates anything in this landing: "limit", or "stop access"
  another 4xx              kept; the same, "unsent"
  none, 5xx, 408, 409 or one without an id: the same, "unsent", and no such call for half an hour
While that switch is on, every call of a landing is counted before it is sent and none goes over OMA_API_LAND_HOUR, one asked
again neither, and a 403 to any tree is "stop access": no pull request is at fault for it.
GitHub's own time to wait (Retry-After, or the reset time when no call is left) is kept in the file OMA_API_LAND_UNTIL: no call of
this route before it, and tools/rest_merge.sh asks for no merge before it.

.github/merger-group-commit (tools/rest_merge.sh) is on: <main>..<tip> can hold commits that merge many pull requests at once
("[group] <N> pull requests": its parents are the main before it, then the N reviewed heads, and its message has a line for
each). Such a commit is one tree call with its N files and one commit call: 3 calls for a whole group, with the update of main.
merger-api-trees is not used then; 401, 403 to the tree and the limits end the landing as with it. When GitHub refuses such a
commit (403, 404, 422), commits of half its heads, and so on, tell which head it does not take (7 calls at most for 36; they are in
no branch): "refused", the commit and that head. With no such head, or for another id, "refused" and the commit alone: it is the
form that GitHub does not take.

Everything is sent with the job's GITHUB_TOKEN, as the Git pushes are, and as tools/review_vote.py makes its commits on main
(an update of main by the App would start the push workflows). A tree or a commit made twice is the same one, so an unanswered
one is asked again. Objects that never reach main are in no branch. No answer of GitHub's is printed, only its status.
"""
import concurrent.futures
import datetime
import os
import re
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from api_objects import BAD, OID, ZERO, NoAnswer, git, number, oid_of  # noqa: E402
from rest_merge import PATH, PAUSE, Rest, ask, content_left, content_sent, keep, members, waits  # noqa: E402

HOUR = 440   # (OMA_API_LAND_HOUR)
SLOW = re.compile(r"abuse|spam|too (many|quickly|fast)|rate limit", re.I)   # (GitHub's 422 also means "the endpoint has been spammed")
PERSON = re.compile(r"(.+) <([^<>\n]+)> ([0-9]{9,10}) ([+-])([0-9]{2})([0-9]{2})")


class End(Exception):
    """The word to print, and the commit it is about. why: GitHub's status, "id" for another id than ours, None: nothing was sent."""
    why = None


def no(why, *words):
    end = End(*words)
    end.why = why
    return end


def person(line):
    name, mail, at, sign, hours, minutes = PERSON.fullmatch(line).groups()
    zone = datetime.timezone((-1 if sign == "-" else 1) * datetime.timedelta(hours=int(hours), minutes=int(minutes)))
    return {"name": name, "email": mail, "date": datetime.datetime.fromtimestamp(int(at), zone).isoformat().replace("+00:00", "Z")}


def chain(directory, main, tip):
    """[(commit, its tree, what makes it, its files' entries)], the oldest first. NoAnswer for anything but our own merges."""
    found, at = [], tip
    while at != main:
        if len(found) >= 40:
            raise NoAnswer("chain")
        data = git(directory, "cat-file", "commit", at)
        top, _, message = data.decode("utf-8").partition("\n\n")
        lines = [line.split(" ", 1) for line in top.split("\n")]
        heads = [line[1] for line in lines[2:-2]]
        if ([line[0] for line in lines] != ["tree", "parent", *["parent"] * len(heads), "author", "committer"] or not heads
                or oid_of("commit", data) != at):
            raise NoAnswer("commit")
        tree, before = lines[0][1], lines[1][1]
        if any(not OID.fullmatch(oid) for oid in (tree, before, *heads)):
            raise NoAnswer("ids")
        change = git(directory, "diff-tree", "-r", "--no-renames", "--raw", "--no-abbrev", "-z", before, at).decode("utf-8").split("\0")
        entries, group = [], None if len(heads) == 1 else members(message)
        if change.pop() != "" or len(change) != 2 * len(heads) or (len(heads) > 1 and (not group or [row[1] for row in group] != heads)):
            raise NoAnswer("change")
        for meta, path in zip(change[::2], change[1::2]):
            _, mode, _, blob, status = meta.split()
            if not PATH.fullmatch(path) or mode != "100644" or status not in (("A",) if group else ("A", "M")) or blob == ZERO:
                raise NoAnswer("change")
            entries.append({"path": path, "mode": "100644", "type": "blob", "sha": blob})
        if group and sorted((row[2], row[3]) for row in group) != sorted((entry["path"], entry["sha"]) for entry in entries):
            raise NoAnswer("group")
        found.append((at, tree, {"message": message, "tree": tree, "parents": [before, *heads], "author": person(lines[-2][1]),
                                 "committer": person(lines[-1][1])}, entries))
        at = before
    if not found:
        raise NoAnswer("chain")
    return found[::-1]


class Land:
    def __init__(self, repository, seconds):
        self.api, self.made, self.answers, self.lock = Rest(repository, seconds), 0, {}, threading.Lock()
        self.strict, self.kept, self.over = False, False, None   # (merger-api-trees is on; its note; the end, for every thread)
        self.until, self.until_note = 0, os.environ.get("OMA_API_LAND_UNTIL", "")
        if self.until_note and os.path.exists(self.until_note):
            with open(self.until_note, encoding="ascii") as text:
                said = text.read(20).strip()
            # (no time, or one that GitHub cannot have given: an hour after it was written, as in tools/rest_merge.sh)
            good = re.fullmatch("[1-9][0-9]{9}", said) and int(said) <= time.time() + 90000
            self.until = int(said) if good else os.stat(self.until_note).st_mtime + 3600
        self.grouped = False   # (a commit of this landing merges many pull requests)
        self.unsure = False   # (an update of main without an answer: only a read of main tells whether it landed)

    def halt(self, end):
        """The end of the landing for the other threads too, while the trees' switch is on. (A limit: always, in send)"""
        with self.lock:
            if self.strict and (self.over is None or self.over.args[0] == "unsent"):
                self.over = end
        return end

    def heed(self, top, limited):
        """GitHub's own time to wait, for every call from now on and for the next landings."""
        until = waits(top, limited)
        if until > max(time.time(), self.until):
            self.until = until
            keep(self.until_note, f"{until}\n")

    def send(self, method, path, body):
        """(status, answer, whether it is a limit) of one call that changes something, sent once."""
        seconds = self.api.end - time.monotonic()
        if seconds < 1:
            raise End("unsent")
        with self.lock:   # (asked, counted, then sent: four threads cannot take the same last call)
            if self.over:
                raise self.over
            if time.time() < self.until or (self.strict and content_left(number("OMA_API_LAND_HOUR", HOUR)) < 1):
                raise End("limit", "hour")
            content_sent()
            self.made += 1
        status, top, answer = ask(f"repos/{self.api.repository}/{path}", min(30, seconds), method, body, own=True)
        with self.lock:
            self.answers[status] = self.answers.get(status, 0) + 1
        words = str(answer.get("message", "")).lower()
        left = re.search(rb"(?im)^x-ratelimit-remaining: *([0-9]+)$", top)
        limited = status not in (200, 201) and bool(
            status == 429 or re.search(rb"(?im)^retry-after:", top) or "rate limit" in words or (left and int(left[1]) == 0)
            or (self.strict and 400 <= status < 500 and SLOW.search(words)))
        if limited or self.strict:
            with self.lock:   # (at once: no other thread may end on the time to wait alone, which stops nothing for good)
                self.heed(top, limited)
                if limited and (self.over is None or self.over.args[0] == "unsent"):
                    self.over = no(status, "limit")
        return status, answer, limited

    def make(self, path, body, oid, commit, tries=3):
        """The object <oid> on GitHub."""
        for again in range(tries):
            if again:
                with self.lock:
                    if content_left(number("OMA_CONTENT_HOUR", 480)) < 1:
                        raise End("limit", "hour")
            status, answer, limited = self.send("POST", path, body)
            if limited:
                raise self.over
            if status in (200, 201):
                if answer.get("sha") != oid:
                    raise no("id" if OID.fullmatch(str(answer.get("sha", ""))) else 0, "stop", commit)
                return
            if 400 <= status < 500 and status not in (408, 409):   # (409: GitHub is busy with the repository)
                if self.strict and (status == 401 or (status == 403 and path == "git/trees")):
                    raise self.halt(no(status, "stop", "access"))
                raise no(status, "stop" if status == 401 else "refused", commit)
            time.sleep(PAUSE * (again + 1))
        raise no(status, "unsent")


def room(calls):
    if content_left(number("OMA_API_LAND_HOUR", HOUR)) < calls:   # (what is left is for the merges one by one)
        raise End("limit", "hour")


def packs(control):
    """(the merges whose trees one call makes, the switch's line): (1, "") when it is off or was given up."""
    note = os.environ.get("OMA_API_TREES_NOTE")
    try:
        with open(os.path.join(os.path.dirname(control), "merger-api-trees"), encoding="ascii") as text:
            line = text.read(100)
        said = re.fullmatch(r"on ([1-9][0-9]{9}) ([2-9]|1[0-2])\n?", line)
        if not said or not note or not os.environ.get("OMA_CONTENT_CALLS") or int(said[1]) <= time.time():
            return 1, ""
        if os.path.exists(note):
            with open(note, encoding="ascii") as text:
                was = text.read(100)
            if was == line or (was == "wait" and time.time() - os.stat(note).st_mtime < 1800):
                return 1, ""
    except (OSError, ValueError):
        return 1, ""
    return int(said[2]), line


def give_up(work, why, line):
    """No more trees of trees: until the switch's line is changed, or ("wait") for half an hour."""
    note = os.environ["OMA_API_TREES_NOTE"]
    print(f"api land: no more trees of trees ({why})", file=sys.stderr)
    with work.lock:
        if line == "wait" and work.kept:   # (given up for longer already)
            return
        work.kept = work.kept or line != "wait"
        keep(note, line)


def pack(base, trees, files):
    """(what makes the tree of these trees, its id)."""
    entries, raw = [], b""
    for n, (tree, some) in enumerate(zip(trees, files)):
        entries.append({"path": f"m{n:02}", "mode": "040000", "type": "tree", "sha": base})
        entries += [{**entry, "path": f"m{n:02}/{entry['path']}"} for entry in some]
        raw += b"40000 m%02d\0" % n + bytes.fromhex(tree)
    return {"tree": entries}, oid_of("tree", raw)


def make_trees(work, base, todo, files, size, line):
    """Every merge's tree on GitHub. The commits whose tree was made inside a tree of trees only."""
    def one(n):
        work.make("git/trees", {"base_tree": base, "tree": files[n]}, todo[n][1], todo[n][0])

    def several(part):
        """Whether GitHub made them. False: a plain no to this form (404, 422, another id). Anything else ends the landing."""
        body, oid = pack(base, [todo[n][1] for n in part], [files[n] for n in part])
        try:
            work.make("git/trees", body, oid, todo[part[0]][0], tries=1)
        except End as end:
            if end.why is None:   # (nothing was sent)
                raise
            if end.why in (404, 422, "id"):
                give_up(work, end.why, line)
                return False
            known = end.args[0] == "limit" or end.why in (401, 403)
            give_up(work, end.why, line if known or 400 <= end.why < 500 and end.why not in (408, 409) else "wait")
            raise work.halt(end if known else no(end.why, "unsent"))
        return True

    def each(call, rows):
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            made = [pool.submit(call, row) for row in rows]
            for done in made:
                if done.exception():
                    pool.shutdown(wait=False, cancel_futures=True)
                    break
        if work.over:
            raise work.over
        return [done.result() for done in made]

    if size < 2:
        each(one, range(len(todo)))
        return set()
    parts = [range(at, min(at + size, len(todo))) for at in range(0, len(todo), size)]
    took = [several(parts[0])]   # (alone: a GitHub that does not take it is asked once)
    took += each(several, parts[1:]) if took[0] else [False] * (len(parts) - 1)
    inside = {todo[n][0] for part, made in zip(parts, took) if made for n in part}
    left = [n for n in range(len(todo)) if todo[n][0] not in inside]
    if left:
        room(len(left) + len(todo) + 1)
        each(one, left)
    return inside


def look(api, main):
    """OMA_API_LAND_LOOK (.github/merger-api-fit is on): another writer was first, so no more calls for this chain."""
    if os.environ.get("OMA_API_LAND_LOOK") != "1":
        return
    try:
        now = api.main()
    except BAD:   # (not read: the last look, right before the update, decides)
        return
    if now != main:
        raise End("moved")


def culprit(work, body):
    """(the head that GitHub refuses among those of a group's commit,), or () when it refuses none alone."""
    def refuses(heads):
        status, _, limited = work.send("POST", "git/commits", {**body, "parents": [body["parents"][0], *heads]})
        if limited:
            raise work.over
        if status not in (200, 201, 403, 404, 422):
            raise End("unsent")
        return status not in (200, 201)

    heads, sure = body["parents"][1:], False
    while len(heads) > 1:
        half = heads[:len(heads) // 2]
        sure = refuses(half)
        heads = half if sure else heads[len(half):]
    return (heads[0],) if sure or refuses(heads) else ()


def land(work, directory, main, tip, control):
    api = work.api
    with open(control, encoding="ascii") as text:
        switch = text.read()
    todo = chain(directory, main, tip)
    if api.main() != main:
        raise End("moved")
    work.grouped = any(len(body["parents"]) > 2 for _, _, body, _ in todo)
    size, line = (1, "") if work.grouped else packs(control)
    work.strict = size > 1 or work.grouped
    room(-(-len(todo) // size) + len(todo) + 1)
    base, began = git(directory, "rev-parse", f"{main}^{{tree}}").decode().strip(), time.monotonic()
    # Every tree is main's with the files so far, so none waits for another. (a path twice: the later file)
    entries, files = {}, []
    for _, _, _, some in todo:
        entries.update((entry["path"], entry) for entry in some)
        files.append(list(entries.values()))
    inside = make_trees(work, base, todo, files, size, line)
    trees = time.monotonic()
    for n, (commit, tree, body, _) in enumerate(todo):
        if n % 12 == 0:
            look(api, main)
        try:
            work.make("git/commits", body, commit, commit)
        except End as end:
            if len(body["parents"]) > 2 and end.why in ("id", 403, 404, 422):
                raise End("refused", commit, *(culprit(work, body) if end.why != "id" else ())) from None
            if end.why not in (404, 422) or commit not in inside:
                raise
            # Is it this pull request, or a tree that GitHub knows inside another one only? Its own tree, and once more.
            room(len(todo) - n + 2)
            work.make("git/trees", {"base_tree": base, "tree": files[n]}, tree, commit)
            work.make("git/commits", body, commit, commit)
            give_up(work, "a commit wants its own tree", line)
            rest = [m for m in range(n + 1, len(todo)) if todo[m][0] in inside]
            room(len(rest) + len(todo) - n)
            inside = make_trees(work, base, [todo[m] for m in rest], [files[m] for m in rest], 1, "")
    merges = sum(len(body["parents"]) - 1 for _, _, body, _ in todo)
    print(f"api land: {merges} merges, {f'{len(todo)} commits' if work.grouped else f'{size} a tree call'}, trees {trees - began:.1f}s, commits {time.monotonic() - trees:.1f}s",
          file=sys.stderr)
    for _ in (0, 1):   # (the same update twice changes main once)
        if api.end - time.monotonic() < 20:
            raise End("unsent")
        with open(control, encoding="ascii") as text:
            if text.read() != switch or int(switch.split()[1]) <= time.time():
                raise End("unsent")
        now = api.main()
        if now == tip:
            return
        if now != main:
            raise End("moved")
        before, work.unsure = work.unsure, True
        try:
            status, answer, limited = work.send("PATCH", "git/refs/heads/main", {"sha": tip, "force": False})
        except End:   # (not sent)
            work.unsure = before
            raise
        if status == 200 and answer["object"]["sha"] == tip:
            return
        plain = 400 <= status < 500 and status not in (408, 409)
        if plain:   # (this one changed nothing)
            work.unsure = before
        if limited:
            raise End("limit")
        if plain:
            # (another writer was first: GitHub says so in more than one way, main says it for sure)
            if work.strict and status in (401, 403):
                raise End("stop", "access")
            raise End("moved" if status == 422 and api.main() != main else "stop")
        time.sleep(PAUSE)
    raise End("unsent")


def run(args):
    directory, main, tip, seconds, control = args
    if not OID.fullmatch(main) or not OID.fullmatch(tip):
        raise NoAnswer("arguments")
    work = Land(os.environ["REPO"], int(seconds))
    try:
        land(work, directory, main, tip, control)
        said = ("landed",)
    except End as end:
        said = end.args
        if work.unsure:   # (with why nothing more may be asked, when GitHub said so after the unanswered update)
            said = ("lost", said[-1]) if work.strict and said in (("stop", "access"), ("limit",)) else ("lost",)
    except BAD as error:   # (a read, or something here)
        print(f"api land: ended ({type(error).__name__}: {str(error)[:60] if isinstance(error, NoAnswer) else '-'})", file=sys.stderr)
        said = ("lost" if work.unsure else "unsent",)
    answers = ",".join(f"{status}:{n}" for status, n in sorted(work.answers.items()))
    print(f"api land: {said[0]} calls={work.made} answers={answers or '-'}", file=sys.stderr)
    print(*said, sep="\t", flush=True)
    return 0 if said[0] == "landed" else 1


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
