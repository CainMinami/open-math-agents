"""Group commits (one commit of main, many pull requests) as every reader sees them: tools/group_landing.py itself, then
credit.sh, verdict_one.sh, sweep_dead.py, dead_door.py, land_audit.py, batch_lib.sh, accept_mirror.sh, credit_backfill.py,
credit_retries.py, export-evidence.mjs, history.mjs, pr_ledger.py and review_vote.py. A real repository; GitHub is a small
`gh` that answers from it. Forged messages are in a contributor's own commits: reachable from main, never on its line."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
T0 = 1798999200   # 2027-01-03T18:00:00Z
BOT = "41898282+github-actions[bot]@users.noreply.github.com"

GH = r'''
import json, os, re, subprocess, sys
args = sys.argv[1:]
repo = os.environ["FAKE_REPO"]
def git(*a): return subprocess.run(["git", "-C", repo, *a], capture_output=True, text=True, check=True).stdout
assert args[0] == "api", args
args = args[1:]; jq = None; include = False; url = None
while args:
    a = args.pop(0)
    if a == "--jq": jq = args.pop(0)
    elif a in ("-X", "-H"): args.pop(0)
    elif a == "-i": include = True
    else: url = a
with open(os.environ["FAKE_CALLS"], "a") as f: f.write(url + "\n")
if os.path.exists(repo + "/down"): sys.exit(1)
def stamp(t): return subprocess.run(["date", "-u", "-d", "@" + t, "+%Y-%m-%dT%H:%M:%SZ"], capture_output=True, text=True).stdout.strip()
def commit(sha, files=False):
    t, p, m = git("log", "-1", "--format=%ct%n%P%n%B", sha).split("\n", 2)
    c = {"sha": sha, "parents": [{"sha": x} for x in p.split()], "committer": {"login": "github-actions[bot]"},
         "commit": {"message": m.rstrip("\n"), "committer": {"date": stamp(t)}}}
    if files:
        c["files"] = []
        for line in git("diff-tree", "-r", "--raw", "--no-abbrev", "--no-renames", p.split()[0], sha).splitlines():
            meta, name = line.split("\t"); meta = meta.split()
            text = git("cat-file", "blob", meta[3]) if meta[4] != "D" else ""
            rows = text.splitlines()
            c["files"].append({"filename": name, "sha": meta[3], "status": {"A": "added", "M": "modified", "D": "removed"}[meta[4]],
                               "patch": "@@ -0,0 +1,%d @@\n" % len(rows) + "\n".join("+" + r for r in rows)})
    return c
path = url.split("repos/o/r/", 1)[1]
if m := re.fullmatch(r"commits\?sha=(\w+)&per_page=100", path): out = [commit(s) for s in git("rev-list", "-100", m[1]).split()]
elif m := re.fullmatch(r"commits/(\w+)", path): out = commit(m[1], True)
elif m := re.match(r"compare/main\.\.\.(\w+)", path):
    base = git("merge-base", "main", m[1]).strip()
    out = {"status": "behind" if base == m[1] else "diverged", "merge_base_commit": {"sha": base},
           "base_commit": {"sha": git("rev-parse", "main").strip()}}
elif path.startswith("activity?"):
    page = int((re.search(r"page_no=(\d+)", path) or [0, 1])[1])
    rows = json.load(open(repo + "/pushes.json")); out = rows[100 * page - 100:100 * page]
    if include: print("HTTP/2.0 200 OK" + ('\nLink: <https://api.github.com/repos/o/r/activity?page_no=%d>; rel="next"' % (page + 1)
                      if rows[100 * page:] else "") + "\n")
elif m := re.fullmatch(r"pulls/(\d+)", path): out = json.load(open(f"{repo}/pulls/{m[1]}.json"))
elif m := re.fullmatch(r"pulls/(\d+)/files", path):
    try: out = json.load(open(f"{repo}/files/{m[1]}.json"))
    except OSError: sys.exit(1)
else: sys.exit("unexpected " + path)
text = json.dumps(out)
if jq:
    r = subprocess.run(["jq", "-r", jq], input=text, text=True, capture_output=True); print(r.stdout, end=""); sys.exit(r.returncode)
print(text)
'''


def load(name):
    spec = importlib.util.spec_from_file_location("t_" + name, TOOLS / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules.setdefault(name, module)
    spec.loader.exec_module(module)
    return module


gl = load("group_landing")


class World(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.top = Path(tmp.name)
        self.repo, self.work = self.top / "repo", self.top / "work"
        self.repo.mkdir(), self.work.mkdir()
        self.git("init", "-q", "-b", "main")
        for name in ("pulls", "files"):
            (self.repo / name).mkdir()
        bin_ = self.top / "bin"
        bin_.mkdir()
        (bin_ / "gh.py").write_text(GH)
        (bin_ / "gh").write_text(f'#!/bin/sh\nexec {sys.executable} -I "{bin_}/gh.py" "$@"\n')
        (bin_ / "curl").write_text('#!/bin/sh\ncp credit.json "$POSTED"\necho \'{"ok":true}\'\n')
        for name in ("gh", "curl"):
            (bin_ / name).chmod(0o755)
        self.posted, self.retry, self.calls = (self.top / name for name in ("posted", "retry", "calls"))
        drop = ("CREDIT_PR", "CREDIT_FILES", "MERGE_SHA", "CREDIT_EXPECT_HEAD", "CREDIT_EXPECT_MERGE", "LEDGER_FILE",
                "ACTIONS_ID_TOKEN_REQUEST_URL", "GITHUB_WORKSPACE", "GIT_DIR")
        self.env = {**{k: v for k, v in os.environ.items() if k not in drop}, "PATH": f"{bin_}:{os.environ['PATH']}",
                    "REPO": "o/r", "FAKE_REPO": str(self.repo), "FAKE_CALLS": str(self.calls), "POSTED": str(self.posted),
                    "CREDIT_RETRY_FILE": str(self.retry), "GH_GET_PAUSE": "0"}
        self.now, self.pushes = T0, []
        self.tip = self.seed = self.commit({"proofs/Old.lean": "old\n"}, [], "seed (#1)", at=T0 - 86400 * 9)   # (before the first group commit there can be)
        self.push()

    def git(self, *args, **kw):
        return subprocess.run(["git", "-C", str(self.repo), *args], capture_output=True, text=True, check=True, **kw).stdout.strip()

    def commit(self, files, parents, message, email=BOT, at=None):
        """A commit with the first parent's tree and these files (None: removed)."""
        env = {**os.environ, "GIT_INDEX_FILE": str(self.top / "index")}
        (self.top / "index").unlink(missing_ok=True)
        if parents:
            self.git("read-tree", parents[0], env=env)
        for path, text in files.items():
            if text is None:
                self.git("update-index", "--force-remove", path, env=env)
            else:
                blob = self.git("hash-object", "-w", "--stdin", input=text)
                self.git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", env=env)
        tree = self.git("write-tree", env=env)
        when = f"{at or self.now} +0000"
        env.update(GIT_COMMITTER_NAME="github-actions[bot]", GIT_COMMITTER_EMAIL=email, GIT_AUTHOR_NAME="a", GIT_AUTHOR_EMAIL="a@a",
                   GIT_COMMITTER_DATE=when, GIT_AUTHOR_DATE=when)
        return self.git("commit-tree", tree, *(x for p in parents for x in ("-p", p)), "-F", "-", input=message, env=env)

    def push(self, tip=None):
        self.tip = tip or self.tip
        self.git("update-ref", "refs/heads/main", self.tip)
        self.pushes.insert(0, dict(timestamp=gl.datetime.datetime.fromtimestamp(self.now + 5, gl.datetime.timezone.utc)
                                   .strftime("%Y-%m-%dT%H:%M:%SZ"), after=self.tip))
        (self.repo / "pushes.json").write_text(json.dumps(self.pushes))

    def head(self, n, path=None, text=None, message="work"):
        path = path or f"proofs/P{n}.lean"
        text = text or f"theorem p{n} : True := trivial\n"
        sha = self.commit({path: text}, [self.seed], message, "x@x", self.now - 3600)
        return n, sha, path, self.git("rev-parse", f"{sha}:{path}")

    def message(self, members, trailer=""):
        return (f"[group] {len(members)} pull requests\n\n" + "\n".join(f"Merged-PR: {n} {h} {p} {b}" for n, h, p, b in members)
                + "\n" + trailer)

    def land(self, members, message=None, extra=None, parents=None):
        files = {p: self.git("show", f"{h}:{p}") + "\n" for _, h, p, _ in members}
        self.now += 60
        sha = self.commit({**files, **(extra or {})}, parents or [self.tip, *(m[1] for m in members)], message or self.message(members))
        self.push(sha)
        return sha

    def pull(self, member, merge="group", merged=True, **more):
        n, head, path, _ = member
        at = gl.datetime.datetime.fromtimestamp(self.now + 2, gl.datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        row = dict(number=n, state="closed" if merged else "open", merged=merged, merged_at=at if merged else None, body="", base={"ref": "main"},
                   head={"sha": head}, merge_commit_sha=self.tip if merge == "group" else merge, changed_files=1, user={"login": f"author{n}"},
                   created_at="2027-01-03T10:00:00Z", html_url=f"https://github.com/o/r/pull/{n}", **more)
        (self.repo / f"pulls/{n}.json").write_text(json.dumps(row))
        (self.repo / f"files/{n}.json").write_text(json.dumps([{"filename": path, "status": "added"}]))
        return row

    def graph(self):
        """This runner's graph of main's commits."""
        (self.work / "head-graph.git").mkdir()
        self.git("init", "-q", "--bare", str(self.work / "head-graph.git"))
        self.git("push", "-q", str(self.work / "head-graph.git"), "+main:refs/graph/main")
        self.env["GITHUB_WORKSPACE"] = str(self.work)

    def find(self, n, head, *args):
        self.calls.write_text("")
        r = subprocess.run([sys.executable, "-I", TOOLS / "group_landing.py", "find", "o/r", str(n), head, *args], env=self.env,
                           capture_output=True, text=True)
        self.reads = len(self.calls.read_text().splitlines())
        return (r.returncode, json.loads(r.stdout)) if r.stdout else (r.returncode, None)

    def forge(self, n=77, victim=None):
        """A contributor's own octopus naming pull request 77 for their head, landed through an honest pull request 78."""
        mine, other = victim or self.head(n), self.head(n + 1)
        fake = self.land_side([mine, other])
        member = (n + 3, fake, f"proofs/P{n + 3}.lean", self.git("hash-object", "-w", "--stdin", input="honest\n"))
        return mine, fake, member

    def land_side(self, members):
        files = {p: self.git("show", f"{h}:{p}") + "\n" for _, h, p, _ in members}
        files["proofs/P80.lean"] = "honest\n"
        return self.commit(files, [self.seed, *(m[1] for m in members)], self.message(members))


class Landing(World):
    def test_each_member_is_proven_with_and_without_the_graph(self):
        members = [self.head(n) for n in (11, 12, 13)]
        sha = self.land(members, self.message(members, "\nLand-audit: leanfast proofs/P12.lean\n"))
        self.land([self.head(20), self.head(21)])
        for graph in (False, True):
            if graph:
                self.graph()
            for n, head, path, blob in members:
                for more in ((), ("--only", sha), ("--path", path, "--blob", blob)):
                    rc, got = self.find(n, head, *more)
                    self.assertEqual((rc, got["sha"], got["parent"], got["path"], got["blob"]), (0, sha, self.seed, path, blob))
        self.assertEqual(self.reads, 1)   # (the graph holds the line: only the commit's files are read)
        self.assertEqual(self.find(99, members[0][1])[0], 1)          # another pull request with the same head
        self.assertEqual(self.find(99, members[0][1], "--only", sha)[0], 1)
        self.assertEqual(self.find(12, self.head(12, text="new\n")[1])[0], 2)   # its branch moved
        self.assertEqual(self.find(12, members[1][1], "--path", "proofs/P13.lean")[0], 2)

    def test_forged_messages_earn_nothing(self):
        mine, fake, carrier = self.forge()
        self.land([carrier, self.head(31)])
        self.assertEqual(self.git("merge-base", "main", fake), fake)   # (reachable from main)
        for graph in (False, True):
            if graph:
                self.graph()
            self.assertEqual(self.find(77, mine[1])[0], 1)
            self.assertEqual(self.find(77, mine[1], "--only", fake)[0], 1)
            self.assertEqual(self.find(80, fake)[0], 0)

    def test_a_squash_body_cannot_add_a_commit_to_the_line(self):
        mine, fake, _ = self.forge()
        record = f"{fake} {self.now} {self.seed} {' '.join(self.git('log', '-1', '--format=%P', fake).split()[1:])}\n" + self.message([mine, self.head(78)])
        self.now += 5
        self.push(self.commit({"proofs/Z.lean": "z\n"}, [self.tip, fake], f"Z (#79)\n\n\x1e{record}\x1e\n{record}"))
        self.graph()
        self.assertEqual(self.find(77, mine[1])[0], 1)

    def test_a_message_that_disagrees_is_not_a_group(self):
        a, b, c = (self.head(n) for n in (11, 12, 13))
        good = self.message([a, b])
        parents = [self.seed, a[1], b[1]]
        self.assertEqual(gl.group_members(good, parents), [a, b])
        for message, line in ((good, [self.seed, b[1], a[1]]), (good, parents[:2]), (good, [*parents, c[1]]),
                              (self.message([a, b, c]), parents), (self.message([a, a]), [self.seed, a[1], a[1]]),
                              (self.message([a, (11, *b[1:])]), parents), (self.message([a, (12, b[1], a[2], a[3])]), parents),
                              (good.replace("[group] 2", "[group] 02"), parents), (good.replace("\n\n", "\n", 1), parents),
                              (good.replace("requests", "requests (#9)", 1), parents), (good + "Merged-PR: 9 x\n", parents),
                              (good.replace("proofs/P11", "tools/P11"), parents), (good.replace("proofs/P11", "proofs/../P11"), parents),
                              ("x\n" + good, parents), ("[group] 1 pull requests\n\n" + good.split("\n")[2], parents[:2])):
            self.assertIsNone(gl.group_members(message, line), message)

    def test_files_that_disagree_are_asked_again(self):
        a, b = self.head(11), self.head(12)
        for extra in ({"proofs/More.lean": "more\n"}, {a[2]: "other text\n"}, {"proofs/Old.lean": None}):
            tip = self.tip
            sha = self.land([a, b], extra=extra)
            self.assertEqual(self.find(11, a[1])[0], 2)
            self.assertEqual(subprocess.run([sys.executable, "-I", TOOLS / "group_landing.py", "files", self.repo, sha]).returncode, 1)
            self.tip = tip
        sha = self.land([a, b])
        self.assertEqual(subprocess.run([sys.executable, "-I", TOOLS / "group_landing.py", "files", self.repo, sha]).returncode, 0)
        got = [subprocess.run([sys.executable, "-I", TOOLS / "group_landing.py", "graph", self.repo, tip, *args], capture_output=True, text=True)
               for tip, args in ((sha, ("11", a[1], a[2])), (sha, ("99", a[1], a[2])), (sha, ("11", b[1], a[2])), ("0" * 40, ("11", a[1], a[2])))]
        self.assertEqual([(r.returncode, r.stdout) for r in got], [(0, f"{sha} {self.seed}\n"), (1, ""), (2, ""), (2, "")])

    def test_six_hours_later_without_the_graph(self):
        members = [self.head(n) for n in (11, 12)]
        sha = self.land(members)
        row = self.pull(members[0])
        mine, fake, carrier = self.forge()
        self.land([carrier, self.head(31)])
        for k in range(360):   # a landing a minute, each with a head of its own
            self.now += 60
            side = self.commit({}, [self.seed], "work", "x@x")
            self.tip = self.commit({f"proofs/L{k}.lean": "l\n"}, [self.tip, side], f"L{k} (#{1000 + k})")
            self.push()
        for more in (("--only", sha), ("--merged", row["merged_at"]), ("--only", sha, "--merged", row["merged_at"])):
            rc, got = self.find(11, members[0][1], *more)
            self.assertEqual((rc, (got or {}).get("sha")), (0, sha), more)
            self.assertLess(self.reads, 12)
        self.assertEqual(self.find(77, mine[1], "--only", fake)[0], 1)
        (self.repo / "down").touch()
        self.assertEqual(self.find(11, members[0][1], "--only", sha)[0], 2)

    def test_a_main_from_before_the_landing_is_no_answer(self):
        now = [int(gl.time.time())]
        def run(rows, sha, merged, tip="main", own=None):
            with mock.patch.object(gl, "main_line", lambda *_: iter(rows)), mock.patch.object(gl, "tip_after", lambda *_: tip), \
                    mock.patch.object(gl, "api", lambda *_: {"commit": {"message": "x", "committer": {"date": iso(own or merged)}}}), \
                    mock.patch.dict(os.environ, {"GITHUB_WORKSPACE": "/nonexistent"}):
                try:
                    return gl.on_line("o/r", sha, iso(merged))
                except gl.Unknown:
                    return None
        iso = lambda t: gl.datetime.datetime.fromtimestamp(t, gl.datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        row = lambda name, age: (name * 40, ["0" * 40], now[0] - age, "x (#1)")
        old = [row("9", 9000 + k) for k in range(5)]
        merged = now[0] - 100
        self.assertIsNone(run([row("1", 300), *old], "a" * 40, merged))                                  # before the landing
        self.assertIs(run([row("2", 20), row("1", 300), *old], "a" * 40, merged), False)
        self.assertIs(run([row("1", 300), *old], "a" * 40, merged, tip="1" * 40), False)                 # a recorded tip
        self.assertIs(run([row("2", 20), row("8", 90000), row("a", 130), *old], "a" * 40, merged), True)  # one old date above it
        self.assertIs(run([row("2", 20), *old, row("a", 9100), *old], "a" * 40, merged, own=now[0] - 9100), True)   # marked merged late
        # (a date nobody can read back to, chosen by the branch's author: an answer, not the same reads for ever)
        self.assertIs(run([row("2", 20), *old], "a" * 40, merged, own=10 ** 9), False)
        def long(*_):
            yield from [row("2", 20), *old]
            raise gl.TooLong("x")
        self.assertIs(run(long(), "a" * 40, merged, own=10 ** 9), False)
        # marked merged days late, too far back for one reading: found from main as it was after the commit's own date
        tips = []
        def line(_, __, tip):
            yield from [row("2", 20), *old] if tip == "main" else [row("3", 199000), row("a", 200000)]
            raise gl.TooLong("x")
        with mock.patch.object(gl, "main_line", line), mock.patch.object(gl, "tip_after", lambda _, when, *strict: tips.append(when) or ("main" if len(tips) == 1 else "3" * 40)), \
                mock.patch.object(gl, "api", lambda *_: {"commit": {"committer": {"date": iso(now[0] - 200000)}}}), mock.patch.dict(os.environ, {"GITHUB_WORKSPACE": "/nonexistent"}):
            self.assertIs(gl.on_line("o/r", "a" * 40, iso(merged)), True)
        self.assertEqual(tips, [merged, now[0] - 199400])
        with mock.patch.dict(os.environ, {"PATH": "/nonexistent"}):   # (pushes that cannot be read: asked again)
            self.assertRaises(gl.Unknown, gl.tip_after, "o/r", now[0] - 9000, True)
            self.assertEqual(gl.tip_after("o/r", now[0] - 9000), "main")
        # further back than the pages go: no commits are read for it
        page = b'Link: <x>; rel="next"\n\n[{"timestamp": "%s", "after": "%s"}]' % (iso(now[0]).encode(), b"3" * 40)
        with mock.patch.object(gl.subprocess, "run", lambda *_, **__: mock.Mock(returncode=0, stdout=page)):
            self.assertIsNone(gl.tip_after("o/r", 10 ** 9, True))
            self.assertEqual(gl.tip_after("o/r", 10 ** 9), "3" * 40)

    def test_the_same_lines_in_the_single_file_tools(self):
        def part(name):
            text = (TOOLS / name).read_text()
            start = text.index("GROUP_SUBJECT =")
            return text[start:text.index("    return members\n", start)]
        self.assertEqual(part("sweep_dead.py"), part("group_landing.py"))
        self.assertEqual(part("land_audit.py"), part("group_landing.py"))


class Credit(World):
    def credit(self, n, **env):
        for path in (self.posted, self.retry):
            path.unlink(missing_ok=True)
        self.calls.write_text("")
        r = subprocess.run(["bash", TOOLS / "credit.sh", str(n)], cwd=self.work, env={**self.env, **env}, capture_output=True, text=True)
        return r.returncode, json.loads(self.posted.read_text()) if self.posted.exists() else None, r.stdout + r.stderr

    def test_every_member_once_whatever_github_says(self):
        members = [self.head(n) for n in (11, 12)]
        sha = self.land(members)
        for member in members:
            n, head, path, blob = member
            for merge, merged in (("group", True), (None, True), (head, True), (None, False)):
                self.pull(member, merge, merged)
                for env in ({}, dict(CREDIT_EXPECT_HEAD=head, CREDIT_EXPECT_MERGE=sha)):
                    with self.subTest(n=n, merge=merge, merged=merged, env=bool(env)):
                        rc, sent, out = self.credit(n, **env)
                        self.assertEqual(rc, 0, out)
                        self.assertEqual((sent["pr"], sent["handle"], sent["mergeSha"], sent["merged"], sent["files"], sent["sourceBlob"]),
                                         (n, f"author{n}", sha, True, [{"filename": path, "status": "added"}], blob))
                        self.assertTrue(sent["mergedAt"])
            # GitHub's file list fails: only this pull request's own file, never the 35 others
            self.pull(member)
            (self.repo / f"files/{n}.json").unlink()
            rc, sent, out = self.credit(n)
            self.assertEqual((rc, sent["files"]), (0, [{"filename": path, "status": "added"}]), out)

    def test_same_head_or_forged_line_is_not_credited(self):
        members = [self.head(n) for n in (11, 12)]
        mine, fake, carrier = self.forge()
        sha = self.land([*members, carrier])
        twin = (99, *members[0][1:])
        for k, (member, merge) in enumerate(((twin, sha), (twin, members[0][1]), (mine, fake))):
            self.pull(member, merge)
            self.land([self.head(40 + k), self.head(50 + k)])   # (a "no" needs a main newer than the merge)
            rc, sent, out = self.credit(member[0])
            self.assertEqual((rc, sent), (0, None), out)
            self.assertIn("not credited", out)
        # a receipt names the merger's own landing: one with a forged commit is refused
        self.pull(mine, fake, False)
        self.assertEqual(self.credit(77, CREDIT_EXPECT_HEAD=mine[1], CREDIT_EXPECT_MERGE=fake)[:2], (1, None))
        # a doubt is asked again, never final
        self.pull(mine, None)
        self.assertEqual(self.credit(77)[:2], (1, None))
        self.pull(members[0], sha)
        moved = json.loads((self.repo / "pulls/11.json").read_text())
        moved["head"]["sha"] = self.head(11, text="moved\n")[1]
        (self.repo / "pulls/11.json").write_text(json.dumps(moved))
        self.assertEqual(self.credit(11)[:2], (1, None))
        self.assertEqual(self.retry.read_text(), "11\n")

    def test_credit_backfill_reads_the_members_own_file(self):
        backfill = load("credit_backfill")
        members = [self.head(n) for n in (11, 12)]
        sha = self.land(members)
        got = backfill.read_change(self.repo, members[1][1], sha, 12)
        self.assertEqual(got[:2] + got[3:], ("proofs/P12.lean", "added", b"theorem p12 : True := trivial\n"))
        for n, head in ((11, members[1][1]), (99, members[1][1]), (None, members[1][1])):
            self.assertEqual(backfill.read_change(self.repo, head, sha, n), "receipt_mismatch")
        self.tip = self.seed
        bad = self.land(members, extra={"proofs/More.lean": "more\n"})
        self.assertEqual(backfill.read_change(self.repo, members[1][1], bad, 12), "receipt_mismatch")

    def test_receipts_of_one_left_open_go_the_serial_way(self):
        retries = load("credit_retries")
        group, other = "a" * 40, "b" * 40
        rows = {f"p{n}": {"number": n, "merged": False} for n in (11, 12, 13)}
        seen = []

        def query(head, body, variables, spent):
            seen.append(variables)
            return rows if "pullRequest" in body else {
                f"c{i}": {"messageHeadline": "[group] 2 pull requests" if sha == group else "x (#12)", "parents": {"totalCount": 3 if sha == group else 2}}
                for i, sha in enumerate(variables.values())}
        records = [f"11 {'1' * 40} {group}".encode(), f"12 {'2' * 40} {other}".encode(), b"13"]
        with mock.patch.object(retries, "drain_query", query), mock.patch.dict(os.environ, {"REPO": "o/r"}):
            items = retries.drain_read(records, [0, 0])
        self.assertEqual([items[r] for r in records], [None, "not_merged_yet", "not_merged_yet"])
        self.assertEqual(len(seen), 2)


class Verdict(World):
    def own(self, member, merge="group", merged=True, refused=0):
        self.pull(member, merge, merged)
        text = (TOOLS / "verdict_one.sh").read_text()
        part = lambda name: text[text.index(f"\n{name}() {{") + 1:text.index("\n}\n", text.index(f"\n{name}() {{")) + 3]
        script = f"set -uo pipefail\nsource_dir={TOOLS}\n" + "".join(map(part, ("landed_in_group", "own_landing_group", "own_landing_rest"))).replace(
            '$(dirname "${BASH_SOURCE[0]}")', str(TOOLS)) + f"""
refused_at() {{ return {refused}; }}
LANDED=""; rc=0; own_landing_rest || rc=$?; echo "$rc $LANDED" """
        r = subprocess.run(["bash", "-c", script], cwd=self.work, capture_output=True, text=True,
                           env={**self.env, "PR": str(member[0]), "HEAD_SHA": member[1], "FPATH": member[2]})
        return r.stdout.strip(), r.stderr

    def test_own_landing(self):
        members = [self.head(n) for n in (11, 12)]
        sha = self.land(members)
        for merge, merged in (("group", True), (None, True), (members[0][1], True), (None, False)):
            self.assertEqual(self.own(members[0], merge, merged)[0], f"0 {sha}", (merge, merged))
        twin = (99, *members[0][1:])
        self.land([self.head(40), self.head(41)])            # (a "no" needs a main newer than the merge)
        self.now -= 60
        self.assertEqual(self.own(twin, sha)[0], "1")            # the same head, another pull request
        self.now += 60
        moved = self.commit({"proofs/P11.lean": "moved\n"}, [members[0][1]], "more", "x@x")
        self.assertEqual(self.own((11, moved, "proofs/P11.lean", ""), "c" * 40, False)[0], "1")   # moved before the landing: it ends
        (self.repo / "down").touch()
        self.assertEqual(self.own(members[0])[0], "2")

    def test_own_landing_never_says_no_to_a_member(self):
        members = [self.head(n) for n in (11, 12)]
        self.land(members, extra={"proofs/More.lean": "more\n"})
        self.assertEqual(self.own(members[0])[0], "2")

    def test_late_credit(self):
        members = [self.head(n) for n in (11, 12)]
        sha = self.land(members)
        n, head, path, blob = members[1]
        text = (TOOLS / "verdict_one.sh").read_text()
        start = text.index("\nlanded_in_group() {")
        body = text[start:text.index("\n}\n", text.index("\nrecover_late_credit() {")) + 3].replace('$(dirname "${BASH_SOURCE[0]}")', str(TOOLS))
        (self.work / "rows/.credit").mkdir(parents=True)
        (self.work / "rows/.credit/1.1").write_text(f"{n}\t{head}\t{path}\t{blob}\n")
        for merge in ("group", None, head):
            (self.work / "pr.json").write_text(json.dumps(self.pull(members[1], merge)))
            self.retry.unlink(missing_ok=True)
            r = subprocess.run(["bash", "-c", "set -uo pipefail\ncredit_intent=$OMA_CREDIT_INTENT\n" + body + "\nrecover_late_credit"], cwd=self.work, capture_output=True, text=True,
                               env={**self.env, "PR": str(n), "HEAD_SHA": head, "OMA_CREDIT_INTENT": str(self.work / "rows/.credit/1.1"),
                                    "OMA_ORDER_ROW": str(self.work / "rows/1.1")})
            self.assertEqual((r.returncode, self.retry.read_text() if self.retry.exists() else ""), (0, f"{n} {head} {sha}\n"), r.stderr)


class Readers(World):
    def test_sweep_dead_and_dead_door(self):
        sd = load("sweep_dead")
        members = [self.head(n) for n in (11, 12)]
        mine, fake, carrier = self.forge()
        sha = self.land([*members, carrier])
        base = str(self.repo)
        for ref in ("main", sha):
            self.assertEqual(sd.added_on_main(base, ref, "proofs/P12.lean"), (sha, 12))
            self.assertEqual(sd.landed_by(base, ref, "proofs/Old.lean"), 1)
            self.assertEqual([sd.touched_by_self(base, ref, "proofs/P12.lean", n) for n in (12, 11, 77)], [True, False, False])
            self.assertEqual(sd.merged_numbers(base, ref), {1, 11, 12, 80})
        # main_still_agrees: a landing since the check, by its group line
        for n, want in ((12, False), (13, True)):
            delta = dict(merge_base_commit={"sha": self.seed}, behind_by=0, status="ahead", ahead_by=1, files=[],
                         commits=[{"sha": sha, "commit": {"message": self.git("log", "-1", "--format=%B", sha)}}])
            with mock.patch.object(sd, "live_main", lambda: sha), mock.patch.object(sd, "main_delta", lambda *_: delta):
                self.assertEqual(sd.main_still_agrees(self.seed, n, "proofs/Q.lean"), want)
        door = load("dead_door")
        answer = json.loads(subprocess.run(["gh", "api", f"repos/o/r/commits/{sha}"], env=self.env, capture_output=True, text=True).stdout)
        with mock.patch.object(door, "rest", lambda *_, **__: [answer]):
            self.assertEqual(door.last_change("proofs/P11.lean"), (sha, 11))

    def test_land_audit_plan(self):
        members = [self.head(n) for n in (11, 12, 13)]
        env = "e" * 40
        sha = self.land(members, self.message(members, f"\nLand-audit: leanfast proofs/P12.lean {env}\nLand-audit: leanfast proofs/Other.lean {env}\n"))
        side = self.land_side([self.head(50), self.head(51)])
        forged = self.commit({"proofs/F.lean": "f\n"}, [sha, side], self.message([(50, "1" * 40, "proofs/F.lean", "2" * 40), (51, side, "proofs/G.lean", "3" * 40)]))
        self.push(forged)
        census, state, out = self.top / "census.jsonl", self.top / "state", self.top / "out"
        state.mkdir()
        census.write_text("".join(json.dumps(dict(pr=n, head=h, t=self.now, checker="remote", verdict="accepted", env=env)) + "\n"
                                  for n, h in ((13, members[2][1]), (11, "9" * 40), (50, "1" * 40))))
        r = subprocess.run([sys.executable, "-I", TOOLS / "land_audit.py", "plan", "--repo", self.repo, "--state", state, "--out", out, "--main", forged,
                            "--start-at", self.seed, "--census", census, "--now", str(self.now)], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        la = load("land_audit")
        rows = la.jsonl(out / "queue.jsonl")
        self.assertEqual(sorted((x["pr"], x["head"], x["path"], x["commit"], x["parent"]) for x in rows),
                         [(n, h, p, sha, self.seed) for n, h, p, _ in members[1:]])
        prs = la.jsonl(out / "prs.jsonl")
        self.assertEqual(sorted((x["pr"], x.get("queued", False)) for x in prs), [(11, False), (12, True), (13, True)])
        self.assertTrue(all(map(la.queue_row_ok, rows)) and all(map(la.prs_row_ok, prs)))
        self.assertEqual(sorted(la.changed_paths(self.repo, sha, self.seed)), [m[2] for m in members])

    def test_batch_and_mirror_turns(self):
        members = [self.head(n) for n in (11, 12)]
        sha = self.land(members)
        self.push(self.commit({"proofs/S.lean": "s\n"}, [sha], "[site] 1 file"))
        text = (TOOLS / "batch_lib.sh").read_text()
        group = text[text.index("merger_group() {"):text.index("merger_state() {")]
        run = lambda script: subprocess.run(["bash", "-c", script], env={**self.env, "WS": str(self.repo), "BC": str(self.top)}, capture_output=True, text=True).stdout
        self.assertEqual(run(group + "merger_group main"), f"{sha} {self.now}\n")
        window = text[text.index("merger_window() {"):text.index("merger_yield_for() {")]
        listed = ('git() { if [[ "$*" == *ls-tree* ]]; then printf "100644 blob b3d86404ab540b6e27a80c1e6db0d9c0113e2ddd\\t.github/lanes-merger-window\\n'
                  '100644 blob 3af99eeec11bbfeb1fc5514129c2cd6e97503dbd\\t.github/merger-push-gap\\n"; else command git "$@"; fi; }\n'
                  f"date() {{ echo {self.now + 20}; }}\n")
        self.assertEqual(run(listed + window + "merger_window main"), "150\n")
        mirror = (TOOLS / "accept_mirror.sh").read_text()
        part = mirror[mirror.index("merger_group() {"):mirror.index("merger_history_ok() {")]
        (self.top / "mirror.history").mkdir()
        row = lambda sha, parents, message: dict(sha=sha, time=7, parents=["x"] * parents, message=message)
        for commits, want in (([row("s", 1, "[site] x"), row("g", 3, self.message(members))], "g 7\n"), ([row("g", 4, self.message(members)), row("p", 2, "x (#4)")], "p 7\n"),
                              ([row("b", 2, "[batch] x (#4)")], "")):
            (self.top / "mirror.history/m.json").write_text(json.dumps(dict(commits=commits)))
            self.assertEqual(run(part + "merger_group m"), want)
        part = mirror[mirror.index("conflict_origin() {"):mirror.index("\n}\n", mirror.index("conflict_origin() {")) + 3]
        # verdict_one.sh step_own_parent: who brought the reduction, when its first commit is a group commit
        text = (TOOLS / "verdict_one.sh").read_text()
        ask = text[text.index('  history=$(timeout 20 gh api "repos/$REPO/commits?sha=main&path=$PREREQ&per_page=100" \\\n    --jq "if'):]
        ask = ask[:ask.index('  read -r num n at <<< "$r"')]
        self.pull(members[1])
        gh = ('timeout() { shift; "$@"; }\ngh() { if [[ $2 == *commits?sha* ]]; then command gh api "repos/o/r/commits?sha=main&per_page=100" --jq "[.[] | select(.sha == \\"'
              + sha + '\\")] | $4"; else command gh "$@"; fi; }\n')
        got = run(f"{gh}f() {{\nlocal num history r\nPREREQ=proofs/P12.lean\n{ask}\necho \"$r\"\n}}\nf")
        self.assertEqual(got, "12 author12 2027-01-03T10:00:00Z\n")
        got = run(f"G=(git -C '{self.repo}'); LIVE=main; ORIGIN_LEFT=60; deadline=0; log() {{ :; }}\n{part}\nconflict_origin proofs/P12.lean; echo \"$ORIGIN_R\"")
        self.assertRegex(got, r"^pr\tmain has other bytes at this path from a merged pull request #12 \(" + sha[:12])

    def test_node_readers(self):
        members = [self.head(n) for n in (11, 12)]
        sha = self.land(members)
        commit = json.loads(subprocess.run(["gh", "api", f"repos/o/r/commits/{sha}"], env=self.env, capture_output=True, text=True).stdout)
        script = f"""
import assert from "node:assert/strict";
import {{ groupFile, checkMerge }} from {json.dumps(str(TOOLS / "export-evidence.mjs"))};
import {{ lastOnMain }} from {json.dumps(str(ROOT / "scripts/history.mjs"))};
const commit = {json.dumps(commit)}, head = {json.dumps(members[1][1])};
const say = (over) => () => JSON.stringify({{ sha: commit.sha, head, path: "proofs/P12.lean", blob: {json.dumps(members[1][3])}, ...over }});
assert.equal(groupFile(commit, head, 12, say({{}})).filename, "proofs/P12.lean");
for (const over of [{{ sha: head }}, {{ head: commit.sha }}, {{ path: "proofs/X.lean" }}, {{ blob: head }}]) assert.throws(() => groupFile(commit, head, 12, say(over)));
assert.throws(() => groupFile(commit, head, 99, () => {{ throw new Error("1"); }}));
assert.throws(() => checkMerge(commit, head, 12));
const c = (sha, n, message, date, name = "github-actions[bot]") => ({{ sha, parents: Array(n).fill({{}}), commit: {{ message, committer: {{ name, date }} }} }});
const d = "2027-01-03";
assert.equal(lastOnMain([c("g", 3, "[group] 2 pull requests\\n\\nx", d + "T10:00:00Z"), c("m", 2, "x (#1)", d + "T09:00:00Z")], d), "g");
assert.equal(lastOnMain([c("g", 4, "[group] 2 pull requests", d + "T10:00:00Z"), c("h", 3, "[group] 2 pull requests", d + "T11:00:00Z", "x"), c("m", 2, "x (#1)", d + "T09:00:00Z")], d), "m");
"""
        r = subprocess.run(["node", "--input-type=module", "-e", script], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_ledger_and_review_openers(self):
        ledger = load("pr_ledger")
        node = dict(number=11, state="MERGED", merged=True, mergedAt="2027-01-03T18:01:02Z", headRefOid="a" * 40, mergeCommit={"oid": "b" * 40})
        self.assertEqual(ledger.pr_state(node, 11)[::2], ("MERGED", "b" * 40))
        self.assertEqual(ledger.pr_state({**node, "mergeCommit": None}, 11)[::2], ("MERGED", "a" * 40))
        for bad in ({"mergeCommit": {}}, {"mergeCommit": None, "headRefOid": None}, {"mergeCommit": None, "mergedAt": None}):
            self.assertEqual(ledger.pr_state({**node, **bad}, 11)[0], "UNKNOWN")
        node.pop("mergeCommit")
        self.assertEqual(ledger.pr_state(node, 11)[0], "UNKNOWN")
        with mock.patch.dict(os.environ, {"REPO": "o/r"}):
            votes = load("review_vote")
        members = [self.head(n) for n in (11, 12)]
        sha = self.land(members)
        for member in members:
            self.pull(member)
            row = json.loads((self.repo / f"pulls/{member[0]}.json").read_text())
            row["user"]["id"] = member[0]
            (self.repo / f"pulls/{member[0]}.json").write_text(json.dumps(row))

        def read(pid, path):   # GitHub lists one of the group's pull requests, whichever
            name = path.split("repos/", 1)[1].split("/", 2)[2]
            return [json.loads((self.repo / "pulls/11.json").read_text())] if name.startswith("commits/") else json.loads((self.repo / f"{name}.json").read_text())
        c = dict(sha=sha, parents=[{}] * 3, commit={"message": self.message(members)})
        with mock.patch.object(votes, "opener_read", read), mock.patch.object(votes, "named", lambda *_: None):
            self.assertEqual(votes.brought_by(c, "P12"), ({12: "author12"}, ""))
            self.assertEqual(votes.brought_by({**c, "sha": "f" * 40}, "P12")[0], {})
            self.assertEqual(votes.brought_by(c, "P13")[0], {})


if __name__ == "__main__":
    unittest.main()
