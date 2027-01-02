"""Prepare one group of merge commits locally and verify it before the writer can push."""
import base64
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import uuid


def git(*args, data=None):
    return subprocess.check_output(["git", "-C", "base", *args], input=data)


def verify(commits, requests, main, scratch):
    # Read the finished objects back with commands independent of fast-import.
    # Check both parents and the full raw diff against each actual predecessor.
    log = git("log", "--stdin", "--no-walk=unsorted", "--format=%H %T %P",
              data=b"\n".join(commits) + b"\n").splitlines()
    if len(log) != len(requests):
        return False
    before = main
    tree = git("rev-parse", main + b"^{tree}").strip()
    pairs = []
    for line, commit, (head, _, _, _, _) in zip(log, commits, requests, strict=True):
        oid, after, *parents = line.split()
        if oid != commit or parents != [before, head]:
            return False
        pairs.append(tree + b" " + after)
        tree, before = after, oid
    changes = git("diff-tree", "--stdin", "-r", "--no-renames", "--raw", "--no-abbrev",
                  data=b"\n".join(pairs) + b"\n").splitlines()
    if len(changes) != 2 * len(requests):
        return False
    for i, (_, path, mode, _, blob) in enumerate(requests):
        if changes[2 * i] != pairs[i]:
            return False
        meta, changed = changes[2 * i + 1].split(b"\t")
        old_mode, new_mode, old_blob, new_blob, status = meta.split()
        if changed != path or new_blob != blob or new_mode != b"100644":
            return False
        if status == b"A" and old_mode == b":000000" and old_blob == b"0" * 40:
            continue
        if status != b"M" or mode != b"replace" or old_mode not in (b":100644", b":100755"):
            return False
        old, new = scratch / "old.lean", scratch / "new.lean"
        old.write_bytes(git("cat-file", "blob", old_blob))
        new.write_bytes(git("cat-file", "blob", new_blob))
        result = subprocess.check_output([sys.executable, "-I", "base/tools/prooflen.py", old, new])
        if result.split()[:1] != [b"shorter"]:
            return False
        if subprocess.run([sys.executable, "-I", "base/tools/prooflen.py", "--check-headers", old, new],
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode != 0:
            return False
    return True


def prepare(main, spool, names, scratch):
    rows = [(spool / name).read_bytes().rstrip(b"\n").split(b"\t") for name in names]
    queries = []
    paths = set()
    for _, head, path, mode, _, _, _ in rows:
        if (not re.fullmatch(rb"[0-9a-f]{40}", head)
                or not re.fullmatch(rb"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean", path)
                or mode not in (b"new", b"replace") or path in paths):
            return False
        paths.add(path)
        queries.append(head + b":" + path)
    objects = git("cat-file", "--batch-check=%(objectname) %(objecttype)",
                  data=b"\n".join(queries) + b"\n").splitlines()
    # A head read through REST has no trees here: its file is listed with its blob (tools/thin_heads.sh rest_heads).
    listed = {}
    if os.environ.get("OMA_REST_HEADS"):
        for line in Path(os.environ["OMA_REST_HEADS"]).read_bytes().splitlines():
            head, path, blob = line.split(b"\t")
            listed[head + b":" + path] = blob
    for i, query in enumerate(queries):
        if objects[i].endswith(b" missing") and query in listed:
            objects[i] = git("cat-file", "--batch-check=%(objectname) %(objecttype)", data=listed[query] + b"\n").strip()
    # Requests hold distinct file locks. An existing path for a new-file
    # request is a definite duplicate on this tip, even if a sibling merges.
    existing = {line.split(b"\t", 1)[1] for line in git("ls-tree", main, "--", *paths).splitlines()}
    duplicates = set()
    requests = []
    for name, row, obj in zip(names, rows, objects, strict=True):
        if not re.fullmatch(rb"[0-9a-f]{40} blob", obj):
            return False
        _, head, path, mode, _, encoded, _ = row
        if mode == b"new" and path in existing:
            duplicates.add(name)
        else:
            requests.append((head, path, mode, base64.b64decode(encoded, validate=True), obj.split()[0]))
    if not requests:
        return False

    # A private ref groups Git's object writes. Reset it before publishing any
    # refs. The caller alone pushes, after verify() accepts the whole chain.
    ref = b"refs/oma/group-" + uuid.uuid4().hex.encode()
    identity = ("-c", "user.name=github-actions[bot]", "-c",
                "user.email=41898282+github-actions[bot]@users.noreply.github.com")
    author = git(*identity, "var", "GIT_AUTHOR_IDENT").rstrip(b"\n")
    committer = git(*identity, "var", "GIT_COMMITTER_IDENT").rstrip(b"\n")
    commands = []
    for i, (head, path, _, title, blob) in enumerate(requests, 1):
        parent = main if i == 1 else b":" + str(i - 1).encode()
        commands.extend([b"commit " + ref, b"mark :" + str(i).encode(), b"author " + author,
                         b"committer " + committer,
                         b"data " + str(len(title)).encode(), title, b"from " + parent,
                         b"merge " + head, b"M 100644 " + blob + b" " + path, b""])
    commands.extend([b"reset " + ref, b"", b"done", b""])
    marks = scratch / "marks"
    git("fast-import", "--quiet", "--done", "--export-marks=" + str(marks), data=b"\n".join(commands))
    by_mark = dict(line.split() for line in marks.read_bytes().splitlines())
    commits = [by_mark[b":" + str(i).encode()] for i in range(1, len(requests) + 1)]
    if not verify(commits, requests, main, scratch):
        return False
    accepted = iter(commits)
    for name in names:
        if name in duplicates:
            print(f"{name}\tRULE\talready on main")
        else:
            print(f"{name}\tOK\t{next(accepted).decode('ascii')}")
    return True


def read_commits(commits):
    """{commit: (tree, [parents], message)}"""
    raw, found = git("cat-file", "--batch", data=b"\n".join(commits) + b"\n"), {}
    while raw:
        top, _, raw = raw.partition(b"\n")
        oid, kind, size = top.split(b" ")
        if kind != b"commit":
            raise ValueError("not a commit")
        head, _, message = raw[:int(size)].partition(b"\n\n")
        raw = raw[int(size) + 1:]
        lines = [line.split(b" ", 1) for line in head.split(b"\n")]
        found[oid] = lines[0][1], [line[1] for line in lines if line[0] == b"parent"], message
    return found


def added(before, after):
    """{path: blob} of the plain new files between two trees, and the paths changed in any other way."""
    rows = git("diff-tree", "-r", "--no-renames", "--raw", "--no-abbrev", "-z", before, after).split(b"\0")[:-1]
    new, other = {}, set()
    for meta, path in zip(rows[::2], rows[1::2], strict=True):
        old, mode, _, blob, status = meta.split()
        if status == b"A" and mode == b"100644" and old == b":000000":
            new[path] = blob
        else:
            other.add(path)
    return new, other


def join(main, most, results, spool, scratch):
    """Write again the chain in <results> ("<request>\tOK\t<commit>" rows: one merge for each request, each on the one before
    it, built and checked) with one commit for up to <most> of its new files: parents main and every head, the tree of main with
    those files, the message of tools/rest_merge.sh group_commit_most. The rest keep a commit each, on top. Prints the
    rows, each request with the commit that merges it now; False, and no change, in any doubt or with nothing to join.
    The commits are read back: the last tree is the chain's, and each commit has its heads and adds its files, nothing else."""
    rows = [line.split(b"\t") for line in results.read_bytes().splitlines()]
    chain = [(name, commit) for name, state, commit in rows if state == b"OK"]
    if len(chain) < 2:
        return False
    found = read_commits([commit for _, commit in chain])
    start = git("rev-parse", main + b"^{tree}").strip()
    tree, before = start, main
    new, _ = added(start, found[chain[-1][1]][0])
    requests = []
    for name, commit in chain:
        after, parents, message = found[commit]
        if len(parents) != 2 or parents[0] != before:
            return False
        pull = name.lstrip(b".").split(b".")[1]
        try:   # (the request as it was built; its worker can be gone)
            number, head, path = (spool / os.fsdecode(name)).read_bytes().split(b"\t")[:3]
        except OSError:
            number = head = path = None
        if head != parents[1] or number != pull:
            one, other = added(tree, after)
            path, = [*one, *other]
        requests.append([name, commit, pull, parents[1], path, new.get(path), message])
        tree, before = after, commit
    # The first of each pull request, head and path (also as a disk that ignores case has it) can be joined: Git and GitHub
    # keep a parent once.
    together, apart, seen = [], [], set()
    for row in requests:
        name, _, pull, head, path, blob, message = row
        keys = {pull, head, path.lower()}
        subject, _, rest = message.partition(b"\n")
        ours = (re.fullmatch(rb"[1-9][0-9]{0,8}", pull) and re.fullmatch(rb"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean", path)
                and subject.endswith(b" (#" + pull + b")") and b"Merged-PR:" not in rest)
        (together if blob and ours and not name.endswith(b".alt") and not keys & seen else apart).append(row)
        seen |= keys
    parts = [together[at:at + most] for at in range(0, len(together), most)]
    if parts and len(parts[-1]) == 1:
        apart = sorted(apart + parts.pop(), key=requests.index)
    if not parts:
        return False
    parts += [[row] for row in apart]
    identity = ("-c", "user.name=github-actions[bot]", "-c",
                "user.email=41898282+github-actions[bot]@users.noreply.github.com")
    author = git(*identity, "var", "GIT_AUTHOR_IDENT").rstrip(b"\n")
    committer = git(*identity, "var", "GIT_COMMITTER_IDENT").rstrip(b"\n")
    ref, commands, messages = b"refs/oma/group-" + uuid.uuid4().hex.encode(), [], []
    for i, part in enumerate(parts, 1):
        message = part[0][6]
        if len(part) > 1:
            lines = [b"[group] %d pull requests" % len(part), b""]
            lines += [b"Merged-PR: " + b" ".join((pull, head, path, blob)) for _, _, pull, head, path, blob, _ in part]
            lines += [line for row in part for line in row[6].split(b"\n")[1:] if line.strip()]   # (the land audit's)
            message = b"\n".join(lines)
        messages.append(message)
        commands += [b"commit " + ref, b"mark :%d" % i, b"author " + author, b"committer " + committer,
                     b"data %d" % len(message), message, b"from " + (main if i == 1 else b":%d" % (i - 1)),
                     *(b"merge " + row[3] for row in part)]
        for _, commit, _, _, path, blob, _ in part:
            commands.append(b"M 100644 " + (blob or git("rev-parse", commit + b":" + path).strip()) + b" " + path)
        commands.append(b"")
    commands += [b"reset " + ref, b"", b"done", b""]
    marks = scratch / "marks"
    git("fast-import", "--quiet", "--done", "--export-marks=" + str(marks), data=b"\n".join(commands))
    by_mark = dict(line.split() for line in marks.read_bytes().splitlines())
    commits = [by_mark[b":%d" % i] for i in range(1, len(parts) + 1)]
    found = read_commits(commits)
    if found[commits[-1]][0] != tree:
        return False
    before, tree = main, start
    for part, commit, message in zip(parts, commits, messages, strict=True):
        after, parents, said = found[commit]
        if parents != [before, *(row[3] for row in part)] or said != message:
            return False
        one, other = added(tree, after)
        if len(part) > 1 and (other or one != {row[4]: row[5] for row in part}):
            return False
        if len(part) == 1 and {*one, *other} != {part[0][4]}:
            return False
        before, tree = commit, after
    for row in rows:
        if row[1] != b"OK":
            print(b"\t".join(row).decode("utf-8"))
    for part, commit in zip(parts, commits, strict=True):
        for row in part:
            print(f"{row[0].decode('ascii')}\tOK\t{commit.decode('ascii')}")
    return True


if __name__ == "__main__":
    if sys.argv[1] == "--join":
        with tempfile.TemporaryDirectory(dir=os.getcwd()) as directory:
            try:
                ok = join(sys.argv[2].encode("ascii"), int(sys.argv[3]), Path(sys.argv[4]), Path(sys.argv[5]), Path(directory))
            except (ValueError, KeyError, IndexError, subprocess.CalledProcessError) as error:
                print(f"group commit: not joined ({type(error).__name__})", file=sys.stderr)
                ok = False
        sys.exit(0 if ok else 1)
    with tempfile.TemporaryDirectory(dir=os.getcwd()) as directory:
        ok = prepare(sys.argv[1].encode("ascii"), Path(sys.argv[2]), sys.argv[3:], Path(directory))
    sys.exit(0 if ok else 1)
