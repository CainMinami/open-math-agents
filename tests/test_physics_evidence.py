#!/usr/bin/env python3
"""Tests of tools/physics_claim.py (claims vs output, exact arithmetic) and tools/physics_evidence_check.py (format of a
physics contribution). No network; nothing is executed. Run: python3 -I tests/test_physics_evidence.py
Problems here are clearly marked examples (tests/physics_fixtures.json)."""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "tools"))
import physics_claim as pc  # noqa: E402
import physics_evidence_check as ev  # noqa: E402

FAIL = 0


def ok(cond, name):
    global FAIL
    print(("ok   " if cond else "FAIL ") + name)
    FAIL += not cond


def cmp(claim, out):
    return pc.compare(claim, out)


# certified: exact containment
ok(cmp({"interval": ["1/4", "1/2"]}, 'log\n{"interval": ["1/3", "0.34"]}\n')[0], "certified: inside")
ok(cmp({"interval": ["1/3", "1/3"]}, '["1/3", "1/3"]')[0], "certified: a point interval, list output")
r = cmp({"interval": ["0.3334", "0.34"]}, '{"interval": ["1/3", "0.34"]}')
ok(not r[0] and r[1].startswith("not contained"), "certified: 1/3 < 0.3334 exactly, not contained")
r = cmp({"interval": [0.25, "1/2"]}, '{"interval": ["1/3", "0.34"]}')
ok(not r[0] and "floats are not trusted" in r[1], "certified: float endpoints in the claim refused")
r = cmp({"interval": ["1/4", "1/2"]}, '{"interval": [0.3, 0.4]}')
ok(not r[0] and "not a string" in r[1], "certified: float endpoints in the output refused")
r = cmp({"interval": ["1/2", "1/4"]}, '{"interval": ["1/3", "0.34"]}')
ok(not r[0] and "lo > hi" in r[1], "certified: reversed interval refused")
r = cmp({"interval": ["1/4", "1e5000"]}, '{"interval": ["1/3", "0.34"]}')
ok(not r[0] and "exponent" in r[1], "certified: huge exponents refused (no denial of service)")
r = cmp({"interval": ["1.5/2", "1"]}, '{"interval": ["1/3", "0.34"]}')
ok(not r[0], "certified: mixed decimal fraction refused")
r = cmp({"interval": ["1/0", "1"]}, '["1/3", "1/2"]')
ok(not r[0] and "refused" in r[1], "certified: division by zero refused")
r = cmp({"interval": ["0", "1"], "extra": 1}, '["0", "1"]')
ok(not r[0], "certified: extra keys refused")
# reproducible
ok(cmp({"result": {"e": -0.4431, "n": 3}, "tolerance": "1e-6"}, '{"e": -0.44310000001, "n": 3}') == (True, "reproduced"), "reproducible: within tolerance")
r = cmp({"result": {"e": -0.4431}, "tolerance": "1e-6"}, '{"e": -0.4432}')
ok(not r[0] and r[1].startswith("mismatch"), "reproducible: outside tolerance")
ok(not cmp({"result": [1, 2]}, "[1, 2, 3]")[0], "reproducible: lengths must match")
ok(not cmp({"result": True}, "1")[0], "reproducible: true is not 1")
ok(not cmp({"result": 1.0}, "NaN")[0], "reproducible: NaN refused")
ok(not cmp({"result": 1, "tolerance": 0.5}, "1")[0], "reproducible: tolerance must be a string")
ok(not cmp({"result": 1, "tolerance": "0.5"}, "1")[0], "reproducible: tolerance at most 0.1")
ok(not cmp({"result": 1}, "")[0], "no output")
ok(not cmp({"result": 1}, "not json")[0], "last line must be JSON")
ok(not cmp({"result": 1, "interval": ["0", "1"]}, "1")[0], "a claim is one kind or the other")
r = cmp({"result": 1.0}, "1" + "0" * 400)
ok(not r[0] and r[1].startswith("mismatch"), "reproducible: an integer beyond the float range is a mismatch, not a crash")
ok(cmp({"result": 10 ** 400}, "1" + "0" * 400)[0], "reproducible: the same huge integer matches exactly")

# evidence format
fx = json.load(open(os.path.join(HERE, "physics_fixtures.json"), encoding="utf-8"))
REVIEW = next(c["obj"] for c in fx["cases"] if c["name"] == "valid review proposal")
CERT = next(c["obj"] for c in fx["cases"] if c["name"] == "valid certified proposal with quantity")
LEAN = dict(REVIEW, verify="lean")
pid = REVIEW["id"]
D = f"evidence/physics/{pid}/alice-1"
README = "EXAMPLE ONLY. " + "x" * 220


def files(d):
    return [(p, len(t.encode())) for p, t in d.items()], (lambda p: d[p])


f, rd = files({f"{D}/run.py": "import math\nprint('{\"interval\": [\"0\", \"1\"]}')\n", f"{D}/claim.json": '{"interval": ["0", "1"]}', f"{D}/README.md": README})
ok(ev.check(f, "alice", pid, rd, CERT) == [], "certified: a complete contribution passes")
ok(any("named after you" in e for e in ev.check(f, "bob", pid, rd, CERT)), "certified: the folder carries the author's login")
f2, rd2 = files({f"{D}/run.py": "import socket\n", f"{D}/claim.json": '{"interval": [0, 1]}', f"{D}/README.md": "short"})
e = ev.check(f2, "alice", pid, rd2, CERT)
ok(any("socket" in x for x in e) and any("claim.json" in x for x in e) and any("too short" in x for x in e), "certified: network import, float claim and short README refused")
f3, rd3 = files({f"{D}/run.py": "print(1)", f"{D}/claim.json": '{"result": 1}', f"{D}/README.md": README, f"{D}/data.bin": "x"})
e = ev.check(f3, "alice", pid, rd3, dict(CERT, verify="reproducible"))
ok(any("unexpected files" in x for x in e) and not any("claim.json" in x for x in e), "reproducible: extra files refused, result claim accepted")
f4, rd4 = files({f"{D}/review.md": README})
ok(ev.check(f4, "alice", pid, rd4, REVIEW) == [], "review: review.md passes")
f5, rd5 = files({f"evidence/physics/{pid}/alice-1/review.md": README, f"evidence/physics/{pid}/alice-2/review.md": README})
ok(any("one folder" in x for x in ev.check(f5, "alice", pid, rd5, REVIEW)), "review: one folder per contribution")
f6, rd6 = files({f"evidence/physics/other-problem/alice-1/review.md": README})
ok(any("one folder" in x for x in ev.check(f6, "alice", pid, rd6, REVIEW)), "files of another problem refused")
ok(any("500 KB" in x for x in ev.check([(f"{D}/review.md", 600_000)], "alice", pid, None, REVIEW)), "size limit per file")
# Lean physics problems go through the mathematics flow (statements/<id>.lean, then proofs/<id>.lean): a "Physics
# result:" pull request for one is refused with that instruction, whatever it adds
for fs in ({f"physics/statements/{pid}.lean": "theorem t : True := by\n  sorry\n"},
           {f"physics/proofs/{pid}.lean": "theorem t : True := trivial\n"}, {f"{D}/review.md": README}):
    f7, rd7 = files(fs)
    e = ev.check(f7, "alice", pid, rd7, LEAN)
    ok(len(e) == 1 and f"statements/{pid}.lean" in e[0] and f"OMA.{ev.lean_ns(pid)}" in e[0] and "not a \"Physics result:\"" in e[0],
       "lean: refused with the mathematics route (" + next(iter(fs)) + ")")
ok(ev.check(f4, "alice", "no-such-problem-xyz", rd4) != [], "unknown problem refused")

# recording a checked contribution (tools/physics_record.py)
import tempfile  # noqa: E402
import physics_record as rec  # noqa: E402
with tempfile.TemporaryDirectory() as d:
    for obj in (CERT, dict(REVIEW, id="example-fixture-lean", verify="lean")):
        json.dump(obj, open(os.path.join(d, obj["id"] + ".json"), "w"))
    new, err = rec.record({"results": []}, pid, 5, "certified", ["alice"], "EXAMPLE ONLY: bound", True, "2026-01-01", d)
    ok(err is None and new["results"][0]["verify"] == "certified" and new["results"][0]["signed_off"], "record: a certified result")
    _, err = rec.record({"results": []}, pid, 5, "proved", ["alice"], "EXAMPLE ONLY: bound", False, None, d)
    ok(err and "allows only" in err, "record: an outcome the contract does not allow is refused")
    _, err = rec.record(new, pid, 5, "certified", ["alice"], "EXAMPLE ONLY: bound", False, None, d)
    ok(err and "already recorded" in err, "record: no duplicate")
    _, err = rec.record({"results": []}, "example-fixture-lean", 6, "proved", ["bob"], "EXAMPLE ONLY: proof", True, None, d)
    ok(err is None, "record: a signed-off Lean proof")
    _, err = rec.record({"results": []}, "nope-nope", 6, "proved", ["bob"], "x x x x x", False, None, d)
    ok(err is not None, "record: unknown problem")
    _, err = rec.record({"results": []}, pid, 7, "certified", ["bad login!"], "EXAMPLE ONLY: bound", False, None, d)
    ok(err is not None, "record: logins checked")

# the large class: its list (.github/physics-large), its one data file (certificate.json), and who may add one
import contextlib  # noqa: E402
import io  # noqa: E402
ok(ev.large_prs("# EXAMPLE\n12\n 13\t# why\n\n014\n0\n-5\n15 16\n1e3\n#17\n") == {12, 13}, "large: one number per line, with comments; any other line names nothing")
ok(ev.large_prs("") == set() and ev.large_prs(None) == set() and ev.large_prs("# only comments\n") == set(), "large: an empty list names nobody")
listed = open(os.path.join(HERE, "..", ".github", "physics-large"), encoding="utf-8").read()
ok(all(ev.re.fullmatch(r"[ \t]*([1-9][0-9]{0,8})?[ \t]*(#.*)?", l) for l in listed.splitlines()),
   "large: every line of main's list is a comment or a pull request number")
DIGEST = "ab" * 32
CJ = {"repository": "example-owner/example-repo", "tag": "v1.0", "asset": "example.bin", "sha256": DIGEST, "size": 1000}
ok(ev.certificate(json.dumps(CJ)) == ([], ("https://github.com/example-owner/example-repo/releases/download/v1.0/example.bin", 1000, DIGEST)),
   "certificate: the address is a GitHub release asset, built from the checked fields alone")
ok(ev.certificate(json.dumps(dict(CJ, size=ev.CERT_MAX)))[0] == [] and ev.CERT_MAX == 512_000_000, "certificate: up to 512 MB")
for what, c in {
        "another host": dict(CJ, repository="example.org/x"), "a longer path": dict(CJ, repository="a/b/c"),
        "a repository that climbs": dict(CJ, repository="example-owner/.."), "a repository with ..": dict(CJ, repository="example-owner/a..b"),
        "an address as repository": dict(CJ, repository="https://example.org/a/b"), "a user in the repository": dict(CJ, repository="a@example.org/b"),
        "a tag with a slash": dict(CJ, tag="v1/../../x"), "a tag with a newline": dict(CJ, tag="v1\n"), "an empty tag": dict(CJ, tag=""),
        "an asset with a query": dict(CJ, asset="e.bin?x=1"), "an asset with a fragment": dict(CJ, asset="e.bin#x"),
        "an asset with ..": dict(CJ, asset="a..b"), "an encoded character": dict(CJ, asset="a%2Fb"), "a hidden asset": dict(CJ, asset=".bin"),
        "curl's braces": dict(CJ, asset="{a,b}"), "a space": dict(CJ, asset="a b"), "a name of 101 characters": dict(CJ, asset="a" * 101),
        "an uppercase digest": dict(CJ, sha256=DIGEST.upper()), "a short digest": dict(CJ, sha256="ab"), "a digest that is not text": dict(CJ, sha256=1),
        "more than 512 MB": dict(CJ, size=ev.CERT_MAX + 1), "no byte": dict(CJ, size=0), "a float size": dict(CJ, size=1000.0),
        "a boolean size": dict(CJ, size=True), "a size as text": dict(CJ, size="1000"),
        "one more key": dict(CJ, url="https://example.org/"), "a missing key": {k: v for k, v in CJ.items() if k != "size"},
        "a list": [CJ]}.items():
    e, spec = ev.certificate(json.dumps(c))
    ok(e and spec is None, f"certificate: {what} is refused")
ok(all(ev.certificate(x) == (ev.certificate(x)[0], None) and ev.certificate(x)[0] for x in ("{not json", " " * 2001, None)),
   "certificate: broken JSON, more than 2 KB and no text are refused")
fc = {f"{D}/run.py": "print(1)\n", f"{D}/claim.json": '{"interval": ["0", "1"]}', f"{D}/README.md": README, f"{D}/certificate.json": json.dumps(CJ)}
f8, rd8 = files(fc)
ok(ev.check(f8, "alice", pid, rd8, CERT) == ["unexpected files for the certified contract: certificate.json"],
   "large: certificate.json is refused, as any other file, for a pull request that is not listed")
ok(ev.check(f8, "alice", pid, rd8, CERT, large=True) == [] and ev.check(f8, "alice", pid, rd8, dict(CERT, verify="reproducible"), large=True)
   == ["claim.json: a reproducible claim is {\"result\": ..., \"tolerance\": \"1e-9\"}"], "large: certificate.json is accepted for a listed pull request (certified, reproducible)")
ok(ev.check(f, "alice", pid, rd, CERT, large=True) == [], "large: a listed pull request needs no certificate.json")
f9, rd9 = files(dict(fc, **{f"{D}/certificate.json": json.dumps(dict(CJ, repository="example.org/x"))}))
ok(ev.check(f9, "alice", pid, rd9, CERT, large=True) == ["certificate.json: repository: <owner>/<name> of a public GitHub repository"],
   "large: a certificate.json that names anything else is refused")
f10, rd10 = files(dict(fc, **{f"{D}/data.bin": "x"}))
ok(ev.check(f10, "alice", pid, rd10, CERT, large=True) == ["unexpected files for the certified contract: data.bin"], "large: no other file is added")
f11, rd11 = files({f"{D}/review.md": README, f"{D}/certificate.json": json.dumps(CJ)})
ok(ev.check(f11, "alice", pid, rd11, REVIEW, large=True) == ["unexpected files for the review contract: certificate.json"], "large: nothing changes for the review contract")
ok(any("500 KB" in x for x in ev.check([(f"{D}/run.py", 500_001)], "alice", pid, None, CERT, large=True)), "large: a file is still at most 500 KB")


def cli(*argv):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        status = ev.main(list(argv))
    return status, buf.getvalue().strip()


with tempfile.TemporaryDirectory() as d:
    lst = os.path.join(d, "physics-large")
    open(lst, "w").write("# EXAMPLE\n77\n")
    ok(cli("--class", lst, "77") == (0, "large"), "--class: a listed pull request is large")
    ok(all(cli("--class", lst, n) == (0, "default") for n in ("78", "7", "777", "077", "77\n", " 77", "-77", "", "all", "*")),
       "--class: any other number, and anything that is not a number, is default")
    ok(cli("--class", os.path.join(d, "missing"), "77") == (0, "default") and cli("--class", d, "77") == (0, "default"), "--class: no list, everything is default")
    open(lst, "wb").write(b"\xff\xfe77\n")
    ok(cli("--class", lst, "77") == (0, "default"), "--class: an unreadable list, everything is default")
    cj = os.path.join(d, "certificate.json")
    json.dump(CJ, open(cj, "w"))
    ok(cli("--certificate", cj) == (0, f"https://github.com/example-owner/example-repo/releases/download/v1.0/example.bin\n1000\n{DIGEST}"),
       "--certificate: the address, the size and the SHA-256, one per line (for tools/physics_run.sh)")
    json.dump(dict(CJ, tag="v1/x"), open(cj, "w"))
    st, msg = cli("--certificate", cj)
    ok(st == 1 and msg.startswith("tag:") and "\n" not in msg, "--certificate: the reasons on one line, exit 1")
    os.symlink(lst, os.path.join(d, "link.json"))
    ok(cli("--certificate", os.path.join(d, "link.json"))[0] == 1 and cli("--certificate", os.path.join(d, "none.json"))[0] == 1
       and cli("--certificate", d)[0] == 1, "--certificate: a link, a missing file and a folder are refused")
    # the command line of the check: --large, and nothing without it
    saved, ev.physics_check.DIR = ev.physics_check.DIR, d
    json.dump(CERT, open(os.path.join(d, pid + ".json"), "w"))
    os.makedirs(os.path.join(d, "co", D))
    for path, text in fc.items():
        open(os.path.join(d, "co", path), "w").write(text)
    args = ["--root", os.path.join(d, "co"), "--author", "alice", "--problem", pid] + sorted(fc)
    ok(cli(*args) == (1, "Not accepted:\n  - unexpected files for the certified contract: certificate.json"), "CLI: without --large, certificate.json is refused")
    ok(cli(*args, "--large") == (0, "OK: ready for its check") and cli("--large", *args) == (0, "OK: ready for its check"), "CLI: --large accepts it")
    ev.physics_check.DIR = saved

# the untrusted check workflow: pull_request only, read-only, no secrets, contribution data only via env
wf = open(os.path.join(HERE, "..", ".github", "workflows", "physics-check.yml"), encoding="utf-8").read()
ok("pull_request_target" not in wf.replace("never pull_request_target", ""), "workflow: never pull_request_target")
ok("secrets." not in wf, "workflow: uses no secret")
ok("permissions:\n  contents: read\n  pull-requests: read\n" in wf and "write" not in wf.split("jobs:")[0], "workflow: read-only token")
ok("vars.PHYSICS_CHECKS != 'off'" in wf.split("runs-on:")[0] and "PHYSICS_CHECKS != '0'" not in wf,
   "workflow: the job runs unless PHYSICS_CHECKS=off (a '0' gate is false on fork runs, where vars are null)")
# (.github/read_tree.sh gives Git the token by its environment only: tests/test_read_tree.sh)
ok("actions/checkout@" not in wf and '/commits/main")' in wf and "contents/.github/read_tree.sh?ref=$main" in wf,
   "workflow: the files are read by main's script, which keeps no credentials")
ok(wf.count('read_tree.sh" sparse "$main")') == 1 and "(cd base && PATTERNS=" in wf and "base/tools/physics_evidence_check.py" in wf and "base/tools/physics_run.sh" in wf,
   "workflow: the checks run from main, never from the pull request")
import re as _re
expr_lines = [l for l in wf.splitlines() if "${{" in l]
ok(all(_re.match(r"^\s*([A-Z_]+|run-name|group|if|timeout-minutes):", l) for l in expr_lines),
   "workflow: expressions only in env/if/names/time limits, never inside a run script")
ok(wf.count("::stop-commands::") == 3, "workflow: contribution output printed with workflow commands stopped")
# the large class is main's decision: the list is main's file, and the pull request's number is all that is looked up
ok(wf.count("physics-large") >= 2 and 'python3 -I base/tools/physics_evidence_check.py --class base/.github/physics-large "$PR")' in wf
   and "pr/.github" not in wf and "PR: ${{ github.event.pull_request.number }}" in wf,
   "workflow: the class is read from main's list, by main's tool, for the pull request's number")
ok("/.github/\\n!/.github/*/' READ_LIST=1" in wf and wf.count("/.github/\\n") == 1, "workflow: main's .github files are read for it (never the pull request's)")
ok(wf.count("PHYSICS_CLASS") == 1 and "          PHYSICS_CLASS: ${{ steps.files.outputs.class }}\n" in wf
   and "          CLASS: ${{ steps.files.outputs.class }}\n" in wf and 'if [ "$CLASS" = large ]; then large=(--large); fi' in wf,
   "workflow: the format check and the run get the class that main's list gives, and no other")
ok(not any(v in wf for v in ("PHYSICS_CERTIFICATE", "PHYSICS_TIMEOUT", "curl -L", "wget")), "workflow: it sets no limit and downloads no data file itself (tools/physics_run.sh does)")
import yaml as _yaml  # noqa: E402
_job = _yaml.safe_load(wf)["jobs"]["check"]
_limits = [s.get("timeout-minutes") for s in _job["steps"]]
ok(_job["timeout-minutes"] == 100 and _limits == [None, None, None, "${{ steps.files.outputs.class == 'large' && 60 || 14 }}", None, None],
   "workflow: the run step has 14 minutes (default class: as before, 50 with the reads) or 60 (large class), in a job of 100")

print(f"\n{'FAILED' if FAIL else 'all passed'} ({FAIL} failures)")
sys.exit(1 if FAIL else 0)
