#!/usr/bin/env python3
"""Format check of a contribution to a physics problem (a pull request titled "Physics result: <id>").

    python3 -I tools/physics_evidence_check.py --author <login> --problem <id> [--root <checkout>] <file> [<file> ...]

Files are paths relative to --root (default: this repository), e.g. a checkout of the pull request; the catalogue and
the accepted statements are always read from the repository this script belongs to (main, on the trusted side). It never runs
anything: it checks where the files are, their names, sizes and encoding, and the format of claim.json, against the
problem's verification contract (content/physics/problems/<id>.json):

  lean          refused here: statements/<id>.lean, then proofs/<id>.lean, sent as mathematics (tools/lint.py EXTRA)
  certified     evidence/physics/<id>/<login>-<n>/ with run.py, claim.json {"interval": ["lo", "hi"]}, README.md
  reproducible  evidence/physics/<id>/<login>-<n>/ with run.py, claim.json {"result": ..., "tolerance": "..."}, README.md
  review        evidence/physics/<id>/<login>-<n>/ with review.md

Exit status 0 when the contribution can go to its check, 1 otherwise (the reasons are printed).

The large class (tools/physics_run.sh, PHYSICS_CLASS=large) is only for the pull requests that a maintainer lists on main
in .github/physics-large (one number per line); with none listed, nothing here changes. --large (given by the check only
for such a pull request) also accepts, for the certified and reproducible contracts, a certificate.json:
  {"repository": "<owner>/<name>", "tag": "<release tag>", "asset": "<file name>", "sha256": "<64 hex digits>", "size": <bytes>}
It names ONE data file, an asset of a public GitHub release, of at most 512 MB. The harness, never the program, downloads
it, refuses it unless its size and SHA-256 are the ones written here, and shows it to the program read-only as
certificate.bin next to run.py. Two more uses, for the check workflow and the harness:
    python3 -I tools/physics_evidence_check.py --class <.github/physics-large> <pull request number>   prints large or default
    python3 -I tools/physics_evidence_check.py --certificate <certificate.json>   prints its address, size and SHA-256
"""
import argparse
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import physics_check  # noqa: E402
import physics_claim  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
MAX_TOTAL = 1_000_000
MAX_FILE = 500_000
FILES = {
    "certified": ({"run.py", "claim.json", "README.md"}, set()),
    "reproducible": ({"run.py", "claim.json", "README.md"}, set()),
    "review": ({"review.md"}, set()),
}
# run.py runs without network in a sandbox anyway; these imports would only fail there, so they are refused early.
FORBIDDEN_IMPORT = re.compile(r"^\s*(?:import|from)\s+(socket|subprocess|urllib|http|requests|ctypes|multiprocessing|asyncio)\b", re.M)
# The large class's one data file (see the header). The address is built from these fields alone, so each is a plain name:
# letters, digits, "_", "-" and ".", never "..", never a "/", a "%", a "?" or a "#".
CERTIFICATE = "certificate.json"
CERT_MAX = 512_000_000
CERT_KEYS = {"repository", "tag", "asset", "sha256", "size"}
CERT_NAME = r"[A-Za-z0-9_][A-Za-z0-9._-]{0,99}"
CERT_REPO = re.compile(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}/" + CERT_NAME)
LEAN_FORBIDDEN = re.compile(r"\bsorry\b|^\s*axiom\b|\bnative_decide\b|^\s*#eval\b|\bimplemented_by\b|\bextern\b", re.M)
LEAN_FORBIDDEN_STATEMENT = re.compile(r"^\s*axiom\b|\bnative_decide\b|^\s*#eval\b|\bimplemented_by\b|\bextern\b", re.M)


def load_problem(pid, directory=None):
    d = directory or physics_check.DIR
    p = os.path.join(d, f"{pid}.json")
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]{4,70}", pid or "") or not os.path.isfile(p):
        return None
    try:
        obj = json.load(open(p, encoding="utf-8"))
    except Exception:
        return None
    return obj if not physics_check.check(obj, f"{pid}.json") else None


def large_prs(text):
    """The pull request numbers of .github/physics-large: one per line, '#' starts a comment. Any other line names nothing."""
    out = set()
    for line in (text or "").splitlines():
        s = line.split("#", 1)[0].strip(" \t\r")
        if re.fullmatch(r"[1-9][0-9]{0,8}", s):
            out.add(int(s))
    return out


def certificate(text):
    """(errors, (address, size, sha256) or None) for the text of a certificate.json. Nothing is read or downloaded here."""
    if not isinstance(text, str) or len(text) > 2000:
        return ["larger than 2 KB"], None
    try:
        c = json.loads(text)
    except Exception:
        return ["not valid JSON"], None
    if not isinstance(c, dict) or set(c) != CERT_KEYS:
        return ["one JSON object with exactly the keys " + ", ".join(sorted(CERT_KEYS))], None
    errs = []
    repo, tag, asset, sha, size = (c[k] for k in ("repository", "tag", "asset", "sha256", "size"))
    if not isinstance(repo, str) or not CERT_REPO.fullmatch(repo) or ".." in repo:
        errs.append("repository: <owner>/<name> of a public GitHub repository")
    for k, v in (("tag", tag), ("asset", asset)):
        if not isinstance(v, str) or not re.fullmatch(CERT_NAME, v) or ".." in v:
            errs.append(f"{k}: 1 to 100 letters, digits, '_', '-' and '.' (no '..', no '/')")
    if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{64}", sha):
        errs.append("sha256: the file's SHA-256, 64 lowercase hexadecimal digits")
    if not isinstance(size, int) or isinstance(size, bool) or not (1 <= size <= CERT_MAX):
        errs.append(f"size: the file's size in bytes, an integer from 1 to {CERT_MAX} ({CERT_MAX // 1_000_000} MB)")
    if errs:
        return errs, None
    return [], (f"https://github.com/{repo}/releases/download/{tag}/{asset}", size, sha)


def lean_ns(pid):
    """The namespace of a statement of <pid> (tools/lint.py ssan)."""
    return "S_" + re.sub(r"[^A-Za-z0-9]", "_", pid)


def check(files, author, pid, read=None, problem=None, statements_root=ROOT, large=False):
    """Errors for a contribution. files: list of (path, size); read(path) -> str (the file's text);
    problem: the problem's JSON (loaded from the catalogue when None); large: the pull request is listed on main in
    .github/physics-large (a certified or reproducible contribution may then add certificate.json)."""
    errs = []
    prob = problem if problem is not None else load_problem(pid)
    if not prob:
        return [f"`{pid}` is not a physics problem of the catalogue (content/physics/problems/<id>.json)"]
    if not physics_check.LOGIN_RE.fullmatch(author or ""):
        return ["unknown author"]
    if not files:
        return ["the pull request adds no file"]
    verify = prob["verify"]
    total = sum(s for _, s in files)
    if total > MAX_TOTAL:
        errs.append(f"{total} bytes in all, more than {MAX_TOTAL // 1000} KB")
    paths = [p for p, _ in files]
    big = [p for p, s in files if s > MAX_FILE]
    if big:
        errs.append("files larger than 500 KB: " + ", ".join(big))
    texts = {}
    for p in paths:
        if read is None:
            continue
        try:
            texts[p] = read(p)
        except UnicodeDecodeError:
            errs.append(f"{p}: not UTF-8 text (binary files are not accepted)")
        except OSError as e:
            errs.append(f"{p}: unreadable ({e.strerror})")

    if verify == "lean":
        # Lean physics problems are problems waiting for a statement, like any in data/extra.json (tools/lint.py):
        # statements/<id>.lean (reviewed by people), then proofs/<id>.lean, sent and checked as mathematics is
        # (tools/oma.sh submit, check.sh: guard and axiom audit), not as a "Physics result:" pull request.
        errs.append(f"a Lean physics problem is solved like a mathematics problem: send statements/{pid}.lean (namespace "
                    f"OMA.{lean_ns(pid)}, theorem main := by sorry; reviewed by people), then proofs/{pid}.lean, with the "
                    f"usual submission (tools/oma.sh), not a \"Physics result:\" pull request")
        return errs

    dirs = {os.path.dirname(p) for p in paths}
    dre = re.compile(rf"^evidence/physics/{re.escape(pid)}/([A-Za-z0-9-]+)-(\d+)$")
    m = dre.fullmatch(next(iter(dirs))) if len(dirs) == 1 else None
    if not m:
        errs.append(f"all files go in one folder evidence/physics/{pid}/<your-login>-<n>/")
        return errs
    if m.group(1).lower() != author.lower():
        errs.append(f"the folder must be named after you: evidence/physics/{pid}/{author}-<n>/")
    names = {os.path.basename(p) for p in paths}
    required, optional = FILES[verify]
    if large and verify in ("certified", "reproducible"):
        optional = optional | {CERTIFICATE}
    if names - required - optional:
        errs.append(f"unexpected files for the {verify} contract: " + ", ".join(sorted(names - required - optional)))
    if required - names:
        errs.append(f"missing for the {verify} contract: " + ", ".join(sorted(required - names)))

    by_name = {os.path.basename(p): t for p, t in texts.items()}
    if "claim.json" in by_name:
        try:
            claim = json.loads(by_name["claim.json"])
        except Exception:
            errs.append("claim.json is not valid JSON")
            claim = None
        if claim is not None:
            try:
                if verify == "certified":
                    if not isinstance(claim, dict) or set(claim) != {"interval"}:
                        raise physics_claim.Refused('a certified claim is {"interval": ["lo", "hi"]}')
                    physics_claim.interval(claim["interval"], "claimed")
                else:
                    if not isinstance(claim, dict) or "result" not in claim or set(claim) - {"result", "tolerance"}:
                        raise physics_claim.Refused('a reproducible claim is {"result": ..., "tolerance": "1e-9"}')
                    physics_claim.tolerance(claim)
            except physics_claim.Refused as e:
                errs.append(f"claim.json: {e}")
    if CERTIFICATE in by_name and CERTIFICATE in optional:
        errs += [f"{CERTIFICATE}: {e}" for e in certificate(by_name[CERTIFICATE])[0]]
    if "run.py" in by_name:
        bad = sorted(set(FORBIDDEN_IMPORT.findall(by_name["run.py"])))
        if bad:
            errs.append("run.py: no network or process modules (" + ", ".join(bad) + "): it runs in a sandbox without network")
    for n in ("README.md", "review.md"):
        if n in by_name and len(by_name[n].strip()) < 200:
            errs.append(f"{n}: too short to be read and checked (at least 200 characters)")
        if n in by_name and re.search(r"<\s*/?\s*(script|iframe|object|embed|style)", by_name[n], re.I):
            errs.append(f"{n}: no HTML scripts or embeds")
    return errs


def main(argv):
    if len(argv) == 3 and argv[0] == "--class":
        # large only for a number listed in the file (main's .github/physics-large); no file, or anything else: default
        try:
            listed = large_prs(open(argv[1], encoding="utf-8").read())
        except (OSError, UnicodeDecodeError):
            listed = set()
        print("large" if re.fullmatch(r"[1-9][0-9]{0,8}", argv[2]) and int(argv[2]) in listed else "default")
        return 0
    if len(argv) == 2 and argv[0] == "--certificate":
        try:
            text = open(argv[1], encoding="utf-8").read(2001) if os.path.isfile(argv[1]) and not os.path.islink(argv[1]) else None
        except (OSError, UnicodeDecodeError):
            text = None
        errs, spec = certificate(text) if text is not None else (["not a readable text file"], None)
        print("; ".join(errs) if errs else "\n".join(str(x) for x in spec))
        return 1 if errs else 0
    ap = argparse.ArgumentParser(description="Format check of a physics contribution (never runs it).")
    ap.add_argument("--author", required=True)
    ap.add_argument("--problem", required=True)
    ap.add_argument("--root", default=ROOT, help="where the files are (a checkout of the pull request)")
    ap.add_argument("--large", action="store_true", help="the pull request is listed on main in .github/physics-large: certificate.json is accepted")
    ap.add_argument("files", nargs="+")
    a = ap.parse_args(argv)
    files = []
    root = os.path.realpath(a.root)
    for p in a.files:
        full = os.path.realpath(os.path.join(root, p))
        if not full.startswith(root + os.sep) or os.path.islink(os.path.join(root, p)):
            print(f"{p}: outside the checkout or a symbolic link")
            return 1
        if not os.path.isfile(full):
            print(f"{p}: not a regular file")
            return 1
        files.append((p, os.path.getsize(full)))
    errs = check(files, a.author, a.problem, read=lambda p: open(os.path.join(root, p), encoding="utf-8").read(), large=a.large)
    print("OK: ready for its check" if not errs else "Not accepted:\n  - " + "\n  - ".join(errs))
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
