#!/usr/bin/env python3
"""Pull requests that landed together in ONE commit of main (a group commit), and the proof that one of them did.

The form, written by the merger alone:
  parents  main's tip first, then the reviewed head of each pull request, in filing order (2 to 36 heads);
  tree     the first parent's tree with exactly one added file for each pull request;
  message  "[group] <N> pull requests", an empty line, then N lines "Merged-PR: <number> <head> <path> <blob>" in the
           parents' order, then any trailer lines.

TRUST. Anyone can write such a message in a commit of their own branch, under any name and e-mail, and that commit is
reachable from main once the branch is merged. So the lines count only in a commit of main's FIRST-PARENT line, which
only main's writers add to ("behind" in GitHub's compare answer is reachability, not this), and only when everything
agrees: one head for each line at the same place, no number, head or path twice, and the files the commit adds to its first
parent are the lines' files with the lines' blobs, no more and no less. A pull request that only shares a head with one
of them has no line: it did not land.

  group_landing.py find REPO NUMBER HEAD [--only SHA] [--merged TIME] [--path PATH --blob BLOB]
      One JSON line {"sha","parent","head","path","blob","at"} and exit 0: NUMBER landed at HEAD in that group commit.
      1: it did not (main's line was read back far enough, or SHA is another kind of landing).
      2: not known now (a read failed, main's line is longer than what is read at once, or a group commit on it names
      NUMBER but does not agree): ask again later, never "no".
      --only: no other commit is meant. --merged: GitHub's merged_at, which trails the landing by minutes: a landing over
      BEFORE seconds older is not looked for (without either, back to the first group commit there can be). Reads: the shared graph of main's commits when this runner has it
      ($GITHUB_WORKSPACE/head-graph.git, tools/verdict_one.sh main_graph), then GitHub's REST API (at most PAGES + 2 calls, and PAGES of the pushes to
      main, where the reading starts for a landing over half an hour old).
  group_landing.py line REPO SHA MERGED
      0: SHA is on main's first-parent line; 1: it is not (that line was read back to BEFORE seconds before MERGED, GitHub's
      merged_at of the pull request it is said to land); 2: not known now.
  group_landing.py graph DIR MAIN NUMBER HEAD PATH
      The same from main's first-parent line in a local repository without trees: "SHA PARENT" (0), nothing (1), or not known (2).
      The files are still to be compared:
  group_landing.py files DIR SHA
      0 when SHA's files against its first parent (both commits with their trees in DIR) are its lines' files.
"""
import datetime
import json
import os
import re
import subprocess
import sys
import time

OID = re.compile(r"[0-9a-f]{40}")
PAGES = 20     # of 100 commits, for one answer
DEPTH = 5000   # first-parent commits read from the graph
BEFORE = 7200
# (the form did not exist before: an older landing is never looked for)
FIRST = 1798905600   # 2027-01-02T16:00:00Z


# The same lines are in tools/sweep_dead.py and tools/land_audit.py, which run as single files (tests/test_group_landing.py
# compares them).
GROUP_SUBJECT = re.compile(r"\[group\] ([1-9][0-9]?) pull requests")
GROUP_LINE = re.compile(r"Merged-PR: ([1-9][0-9]{0,8}) ([0-9a-f]{40}) "
                        r"((?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean) ([0-9a-f]{40})")


def group_members(message, parents):
    """[(number, head, path, blob)] of a group commit, or None. Only for a commit on main's first-parent line: a
    contributor can write the same message in a commit of their own."""
    lines = message.split("\n")
    subject = GROUP_SUBJECT.fullmatch(lines[0])
    count = int(subject[1]) if subject else 0
    rows = [GROUP_LINE.fullmatch(line) for line in lines[2:2 + count]]
    if (not 2 <= count <= 36 or len(parents) != count + 1 or lines[1] != "" or len(rows) != count or None in rows
            or any(line.startswith("Merged-PR:") for line in lines[2 + count:])):
        return None
    members = [(int(row[1]), row[2], row[3], row[4]) for row in rows]
    numbers, heads, paths, _ = zip(*members)
    if (list(heads) != list(parents[1:]) or len(set(parents)) != count + 1 or len(set(numbers)) != count
            or len(set(paths)) != count):
        return None
    return members


class Unknown(Exception):
    """Not known now."""


class TooLong(Unknown):
    """More of main's line than is read at once."""


def api(repo, path):
    # (bash: the merger exports its own gh function, with its token and its limits)
    try:
        out = subprocess.run(["bash", "-c", 'gh api "$@"', "gh", f"repos/{repo}/{path}"], capture_output=True, timeout=25)
        return json.loads(out.stdout) if out.returncode == 0 else None
    except (OSError, ValueError, subprocess.SubprocessError):
        return None


def epoch(stamp):
    return int(datetime.datetime.fromisoformat(stamp.replace("Z", "+00:00")).timestamp())


def graph_line(directory, main, depth=DEPTH):
    """main's first-parent commits in a local repository, newest first: (sha, parents, time, message)."""
    try:
        out = subprocess.run(["git", "-C", directory, "log", "--first-parent", f"-z", f"--max-count={depth}",
                              "--format=%H %ct %P%n%B", main, "--"], capture_output=True, timeout=60,
                             env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})   # (an older Git does not know the option)
    except (OSError, subprocess.SubprocessError):
        return []
    rows = []
    # (-z: a message cannot hold the separator, so no text in one can pass for another commit)
    for record in out.stdout.decode("utf-8", "replace").split("\0") if out.returncode == 0 else ():
        top, _, message = record.partition("\n")
        if top:
            sha, when, *parents = top.split(" ")
            rows.append((sha, [parent for parent in parents if parent], int(when), message.rstrip("\n")))
    return rows


def tip_after(repo, when, strict=False):
    """main's first tip at or after that time, by GitHub's record of the pushes to it (a tip of main is on its first-parent
    line), or "main": a page of the record is 100 pushes, one of main's commits a few group commits with their heads.
    strict: a read that fails is Unknown, not a later tip, and a time further back than PAGES is None."""
    tip, url = "main", f"repos/{repo}/activity?ref=refs/heads/main&per_page=100"
    for _ in range(PAGES if time.time() - when > 1800 else 0):
        try:
            out = subprocess.run(["bash", "-c", 'gh api -X GET "$1" -i', "gh", url], capture_output=True, timeout=25)
            head, body = re.split(r"\r?\n\r?\n", out.stdout.decode("utf-8", "replace"), maxsplit=1)
            pushes = [(epoch(row["timestamp"]), row["after"]) for row in json.loads(body)]
        except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
            if strict:
                raise Unknown("the pushes to main could not be read") from error
            return tip
        if out.returncode or pushes != sorted(pushes, key=lambda push: -push[0]):
            if strict:
                raise Unknown("the pushes to main could not be read")
            return tip
        for at, after in pushes:
            if at < when:
                return tip
            tip = after if OID.fullmatch(after) else tip
        following = re.search(r'<([^<>]+)>; rel="next"', head)
        if not following:
            return tip
        url = following[1]
    return None if strict else tip


def main_line(repo, graph, start="main"):
    """main's first-parent commits from GitHub, newest first from `start`, as graph_line's; from the first one that `graph`
    (its answer) has, the graph's. Raises Unknown when a read fails or PAGES are not enough."""
    known, at, rows = {row[0]: index for index, row in enumerate(graph)}, start, {}
    for _ in range(PAGES):
        page = api(repo, f"commits?sha={at}&per_page=100")
        if not isinstance(page, list) or not page:
            raise Unknown("main's commits could not be read")
        try:
            rows.update((row["sha"], row) for row in page)
            if at == "main":   # (git's own order: the commit asked for comes first)
                at = page[0]["sha"]
            while at in rows and at not in known:
                row = rows[at]
                parents = [parent["sha"] for parent in row["parents"]]
                yield at, parents, epoch(row["commit"]["committer"]["date"]), row["commit"]["message"].rstrip("\n")
                if not parents:
                    return
                at = parents[0]
        except (KeyError, TypeError, ValueError, AttributeError) as error:
            raise Unknown("an odd answer for main's commits") from error
        if at in known:
            yield from graph[known[at]:]
            return
    raise TooLong("main's line is longer than what is read at once")


class Back:
    """Was a line of main's commits, newest first, read far enough back to say that a landing is not on it? Five commits in
    a row older than `since` (one pushed by hand can have an old date), or the last ones there are, on a line that is newer than GitHub's merged_at:
    GitHub can answer with the main of a moment ago, which lacks the landing."""
    def __init__(self, since, merged=None, start="main"):
        # (read from a recorded tip, or half an hour later, the line is new enough)
        self.since, self.old = since, 0
        self.fresh = merged if merged and start == "main" and time.time() - merged < 1800 else None

    def far(self, when):
        if self.fresh is not None and when > self.fresh:
            self.fresh = None
        self.old = self.old + 1 if when < self.since else 0
        return self.old >= 5

    def final(self):
        if self.fresh is not None:
            raise Unknown("the main GitHub answered with may be older than the landing")
        return True


def same_files(repo, sha, parents, members):
    """GitHub's list of the commit's changes against its first parent is the lines' files, each added, no other."""
    said = api(repo, f"commits/{sha}")
    try:
        if said["sha"] != sha or [parent["sha"] for parent in said["parents"]] != parents:
            raise Unknown("another commit")
        return sorted((f["filename"], f["status"], f["sha"]) for f in said["files"]) == sorted(
            (path, "added", blob) for _, _, path, blob in members)
    except (KeyError, TypeError) as error:
        raise Unknown("the group commit could not be read") from error


def find(repo, number, head, only=None, merged=None, path=None, blob=None):
    """The landing as a dict, or None when there is none."""
    if merged and epoch(merged) < FIRST:
        return None
    since = max(FIRST, epoch(merged) - BEFORE if merged else 0)
    graph = os.path.join(os.environ.get("GITHUB_WORKSPACE") or "/nonexistent", "head-graph.git")
    rows = graph_line(graph, "refs/graph/main") if os.path.isdir(graph) else []

    def look(line, back):
        """(landing or None, was the answer final?)"""
        for sha, parents, when, message in line:
            if only is None or sha == only:
                members = group_members(message, parents)
                for row in members or ():
                    if row[0] == number:
                        if (row[1] != head or path not in (None, row[2]) or blob not in (None, row[3])
                                or not same_files(repo, sha, parents, members)):
                            raise Unknown(f"{sha} names #{number} but does not agree")
                        at = datetime.datetime.fromtimestamp(when, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                        return dict(sha=sha, parent=parents[0], head=head, path=row[2], blob=row[3], at=at), True
                if only is not None:
                    return None, True
            if back.far(when):
                return None, back.final()
        return None, back.old > 0 and back.final()

    found, final = look(rows, Back(since))
    # (the graph's main can be older than the landing: only a landing found there is an answer, or the commit asked for)
    if found or (final and any(row[0] == only for row in rows)):
        return found
    start = epoch(merged) if merged else None
    if only is not None:
        # (one read tells another kind of landing, and how far back this one can be: a false date in a commit that is not
        # on main's line can only end the search for it)
        said = api(repo, f"commits/{only}")
        try:
            if not group_members(said["commit"]["message"].rstrip("\n"), [parent["sha"] for parent in said["parents"]]):
                return None
            start = epoch(said["commit"]["committer"]["date"])
            since = max(since, start - 3600)
        except (KeyError, TypeError, ValueError, AttributeError) as error:
            raise Unknown("the commit could not be read") from error
    tip = tip_after(repo, start) if start else "main"
    found, final = look(main_line(repo, rows, tip), Back(since, epoch(merged) if merged else start, tip))
    if not final:
        raise Unknown("main's line ends before the answer")
    return found


def on_line(repo, sha, merged):
    """Is the commit on main's first-parent line? A branch brings its own commits to main, with any message and e-mail."""
    graph = os.path.join(os.environ.get("GITHUB_WORKSPACE") or "/nonexistent", "head-graph.git")
    rows = graph_line(graph, "refs/graph/main") if os.path.isdir(graph) else []
    if any(row[0] == sha for row in rows):
        return True
    def there(line, back):
        """True: it is there; False: read back far enough without it; None: the line ends, or is too long, before that."""
        try:
            for at, _, when, _ in line:
                if at == sha:
                    return True
                if back.far(when) and back.final():
                    return False
        except TooLong:
            return None
        return False if back.old and back.final() else None

    merged = epoch(merged)
    tip = tip_after(repo, merged)
    said = there(main_line(repo, rows, tip), Back(merged - BEFORE, merged, tip))
    if said is None:
        raise Unknown("main's line ends, or is too long, before the answer")
    if said:
        return True
    try:
        own = epoch(api(repo, f"commits/{sha}")["commit"]["committer"]["date"])
    except (KeyError, TypeError, ValueError, AttributeError) as error:
        raise Unknown("the commit could not be read") from error
    if own >= merged - BEFORE:
        return False
    # (a pull request can be marked merged long after its landing: main is read once more, from its first push ten minutes
    # after the commit's own date (the clocks differ) back to an hour before it. That date is the branch author's to choose:
    # when it lies further back than can be read, this is the answer, or it would be asked again for ever)
    # (no commits are read then: the whole answer has to come within the 80 s its caller gives the late credit)
    tip = tip_after(repo, own + 600, True)
    return tip is not None and there(main_line(repo, [], tip), Back(own - 3600)) is True


def git_files(directory, sha):
    """`files`: see above."""
    def git(*args):
        return subprocess.run(["git", "-C", directory, *args], capture_output=True, check=True, timeout=60,
                              env={**os.environ, "GIT_NO_LAZY_FETCH": "1"}).stdout.decode("utf-8", "replace")
    top, _, message = git("cat-file", "commit", sha).partition("\n\n")   # (raw: a shallow repository hides the parents)
    parents = re.findall(r"(?m)^parent ([0-9a-f]{40})$", top)
    members = group_members(message.rstrip("\n"), parents)
    if not members:
        return False
    change = git("diff-tree", "-r", "--no-renames", "--raw", "--no-abbrev", "-z", parents[0], sha).split("\0")[:-1]
    found = [(name, *meta.split()[1:]) for meta, name in zip(change[::2], change[1::2])]
    return sorted(found) == sorted((path, "100644", "0" * 40, blob, "A") for _, _, path, blob in members)


def main(args):
    try:
        if args[:1] == ["find"] and len(args) >= 4 and len(args) % 2 == 0:
            repo, number, head = args[1:4]
            extra = dict(zip(args[4::2], args[5::2]))
            if (not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo) or not re.fullmatch(r"[1-9][0-9]{0,8}", number)
                    or not OID.fullmatch(head) or set(extra) - {"--only", "--merged", "--path", "--blob"}
                    or not OID.fullmatch(extra.get("--only", "0" * 40))):
                raise Unknown("bad arguments")
            found = find(repo, int(number), head, extra.get("--only"), extra.get("--merged"),
                         extra.get("--path"), extra.get("--blob"))
            if found:
                print(json.dumps(found, separators=(",", ":")))
            return 0 if found else 1
        if args[:1] == ["line"] and len(args) == 4:
            if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", args[1]) or not OID.fullmatch(args[2]):
                raise Unknown("bad arguments")
            return 0 if on_line(*args[1:]) else 1
        if args[:1] == ["graph"] and len(args) == 6:
            directory, tip, number, head, path = args[1:]
            rows = graph_line(directory, tip, 1000)
            if not rows:
                raise Unknown("the graph could not be read")
            for sha, parents, _, message in rows:
                for row in group_members(message, parents) or ():
                    if row[0] == int(number):
                        if row[1:3] != (head, path):
                            raise Unknown(f"{sha} names #{number} but does not agree")
                        print(sha, parents[0])
                        return 0
            return 1
        if args[:1] == ["files"] and len(args) == 3:
            return 0 if git_files(*args[1:]) else 1
        print(__doc__, file=sys.stderr)
    except Exception as error:   # (any: Python's own status for an error is 1, which means "no" here)
        print(f"group landing: not known now ({type(error).__name__}: {str(error)[:160]})", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
