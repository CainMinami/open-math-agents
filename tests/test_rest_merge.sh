#!/usr/bin/env bash
# The group leader merges a finished group with GitHub's REST merge, one by one, while Git pushes are refused
# (tools/rest_merge.sh, tools/rest_merge.py; switch .github/merger-rest-push). The whole of tools/git_merge.sh runs here,
# against a Git origin whose pushes are refused and a small API server on that same origin. No network. The spool, the
# locks and the clock are the test's own.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); SERVER=""
trap '[[ -z $SERVER ]] || kill "$SERVER" 2>/dev/null || :; rm -rf -- "$T"' EXIT
fail() { echo "FAIL: $*" >&2; tail -n 25 "$T"/gm.*.log "$T/ws/merger_out.txt" "$T/calls" >&2 2>/dev/null || :; exit 1; }
real_git=$(command -v git)
gh() { command gh "$@"; }; export -f gh   # (the merger's own is a function too)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t TZ=UTC T real_git
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
O=$T/origin.git
mkdir -p "$T/bin"

# --- GitHub's API, for the few requests made: on the origin itself. $T/fault: what goes wrong, one word a line.
cat > "$T/server.py" <<'P'
import base64, datetime, http.server, json, os, re, subprocess, sys, threading
T, O = os.environ["T"], os.environ["T"] + "/origin.git"
def git(*a, data=None, env=None, ok=True):
    r = subprocess.run([os.environ["real_git"], "--git-dir", O, *a], input=data, capture_output=True, env={**os.environ, **(env or {})})
    if ok and r.returncode: raise ValueError(r.stderr)
    return r.stdout.decode().strip() if ok else r.returncode
def fault(word):
    """Once for each line of $T/fault."""
    try: lines = open(T + "/fault").read().split("\n")
    except OSError: return False
    if word not in lines: return False
    lines.remove(word); open(T + "/fault", "w").write("\n".join(lines)); return True
def stays(word):   # (a line that is not used up)
    try: return word in open(T + "/fault").read().split("\n")
    except OSError: return False
def answer(kind):
    """What a line "<kind> <status> [header=value,... [words]]" of $T/fault says, once."""
    try: lines = open(T + "/fault").read().split("\n")
    except OSError: return None
    for line in lines:
        if line.startswith(kind + " "):
            fault(line); _, code, top, *words = (line + " -").split(" ", 3)
            return int(code), {"message": " ".join(words).removesuffix(" -") or "no"}, dict(x.split("=") for x in top.split(",") if "=" in x)
    return None
def stamp(p):
    t = datetime.datetime.fromisoformat(p["date"].replace("Z", "+00:00"))
    return f"{p['name']} <{p['email']}> {int(t.timestamp())} +0000"
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def say(self, code, body, top={}):
        data = json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Length", str(len(data))); [self.send_header(k, v) for k, v in {"x-ratelimit-remaining": "14000", **top}.items()]
        self.end_headers(); self.wfile.write(data)
    def do(self):
        body = json.loads(self.rfile.read(int(self.headers.get("Content-Length") or 0)) or "null")
        token = self.headers.get("Authorization", "").removeprefix("token ")
        path = self.path.removeprefix("/repos/o/r/")
        open(T + "/calls", "a").write(f"{self.command} {path} {token}\n")
        main = git("rev-parse", "refs/heads/main")
        if os.path.exists(T + "/dark"): return self.say(502, {})
        if path == "/graphql" or path == "graphql":
            repo = {"nameWithOwner": "o/r", "main": {"name": "main", "target": {"__typename": "Commit", "oid": main}}}
            for n in sorted(set(re.findall(r"number:(\d+)", body["query"]))):
                head = git("rev-parse", f"refs/pull/{n}/head")
                repo[f"p{n}"] = {"number": int(n), "state": "MERGED" if n in merged else "OPEN", "isDraft": False, "baseRefName": "main", "headRefOid": head,
                                 "headRefName": f"b{n}", "headRef": {"name": f"b{n}", "target": {"__typename": "Commit", "oid": head}}}
            return self.say(200, {"data": {"repository": repo}})
        if self.command == "GET" and path == "git/ref/heads/main":
            if fault("unread"): return self.say(502, {})
            return self.say(200, {"ref": "refs/heads/main", "object": {"type": "commit", "sha": main}})
        if self.command == "GET" and path.startswith("compare/"):
            a, b = path[8:].split("?")[0].split("...")
            c = git("rev-list", "--reverse", f"{a}..{b}").split()
            return self.say(200, {"status": "ahead", "behind_by": 0, "base_commit": {"sha": a}, "total_commits": len(c), "commits": [{"sha": x} for x in c],
                "merge_base_commit": {"sha": a}, "files": changed(a, b)})
        if self.command == "GET" and path.startswith("pulls/"):
            n = path[6:]
            for word in ("other", "proofs/p12.R1.H1.lean", "proofs/p12.lean", "proofs/tw.R2.H1.lean", ".github/land-audit-stop", "-proofs/two.lean"):
                if fault(f"before{n} {word}"): move(at=None if word == "other" else word)
            head, done = git("rev-parse", f"refs/pull/{n}/head"), merged.get(n)
            return self.say(200, {"number": int(n), "state": "closed" if done else "open", "draft": False, "base": {"ref": "main"},
                                  "head": {"sha": head}, "changed_files": 2 if fault("two" + n) else 1, "merged": bool(done), "merge_commit_sha": done,
                                  "mergeable": False if stays("conflict" + n) else None})
        if self.command == "GET" and path.startswith("commits/"):
            if fault("unproven"): return self.say(502, {})
            c = path[8:]
            rows = [r.split("\t") for r in git("diff-tree", "-r", "--raw", "--no-abbrev", f"{c}^1", c).split("\n") if r]
            return self.say(200, {"sha": c, "parents": [{"sha": p} for p in git("log", "-1", "--format=%P", c).split()],
                "author": {"login": "github-actions[bot]"}, "committer": {"login": "web-flow" if git("log", "-1", "--format=%cn", c) == "GitHub" else "github-actions[bot]"},
                "commit": {"message": git("log", "-1", "--format=%B", c), "verification": {"verified": True}},
                "files": [{"filename": r[1], "status": {"A": "added", "M": "modified"}[r[0].split()[4]], "sha": r[0].split()[3]} for r in rows]})
        if self.command == "PUT" and path.startswith("pulls/") and path.endswith("/merge"):
            n = path[6:-6]
            head = git("rev-parse", f"refs/pull/{n}/head")
            if token != "job": return self.say(500, {})
            if (said := answer("put")): return self.say(*said)
            if fault("limit"): return self.say(403, {"message": "You have exceeded a secondary rate limit."})
            if fault("denied" + n): return self.say(403, {"message": "Resource not accessible by integration"})
            if stays("conflict" + n) or fault("notyet" + n): return self.say(405, {"message": "Pull Request is not mergeable"})
            if fault("modified" + n): return self.say(409, {"message": "Head branch was modified. Review and try the merge again."})
            if fault("lost" + n): return self.say(502, {})
            if fault("base"): return self.say(405, {"message": "Base branch was modified. Review and try the merge again."})
            if fault("same" + n): move(n); main = git("rev-parse", "refs/heads/main")
            if fault("race"): move(); main = git("rev-parse", "refs/heads/main")
            if body["sha"] != head: return self.say(409, {"message": "Head branch was modified. Review and try the merge again."})
            if n in merged: return self.say(405, {"message": "Pull Request is not mergeable"})
            if fault("lostbefore"): return self.say(502, {})
            if fault("other"):   # another writer lands the same head as its own commit, and our answer is lost
                c = git("commit-tree", git("merge-tree", "--write-tree", main, head).split("\n")[0], "-p", main, "-p", head, "-m", "[batch] x (#99)")
                git("update-ref", "refs/heads/main", c, main); merged[n] = c
                return self.say(502, {})
            env = {"GIT_COMMITTER_NAME": "GitHub", "GIT_COMMITTER_EMAIL": "noreply@github.com", "GIT_AUTHOR_NAME": "github-actions[bot]"}
            tree = git("merge-tree", "--write-tree", main, head).split("\n")[0]
            c = git("commit-tree", tree, "-p", main, "-p", head, "-m", body["commit_title"] + "\n\n" + body["commit_message"], env=env)
            git("update-ref", "refs/heads/main", c, main); merged[n] = c
            if fault("lostafter"): return self.say(502, {})
            return self.say(200, {"sha": c, "merged": True, "message": "Pull Request successfully merged"})
        # The Git calls: an object that is not here, or a main that is not an ancestor, is refused.
        if path.startswith("git/") and self.command in ("POST", "PATCH"):
            if token != "job": return self.say(500, {})
            here = lambda *oids: all(git("cat-file", "-e", oid, ok=False) == 0 for oid in oids)
            if fault("gitlimit"): return self.say(403, {"message": "You have exceeded a secondary rate limit."})
        if self.command == "POST" and path == "git/trees":
            if fault("treelost"): return self.say(502, {})
            if fault("treerace"): move()
            if not here(*([body["base_tree"]] if "base_tree" in body else []), *(e["sha"] for e in body["tree"])): return self.say(422, {"message": "tree.sha is not a valid blob"})
            several = "base_tree" not in body   # (GitHub's "nested entries": a tree, and the paths that change in it)
            open(T + "/trees", "a").write(f"{'several' if several else 'one'}\n")
            if several and not fault("late") and (said := answer("pack")): return self.say(*said)
            if not several and (said := answer("single")): return self.say(*said)
            env = {"GIT_INDEX_FILE": f"{T}/tree.index.{threading.get_ident()}"}
            git(*(["read-tree", "--empty"] if several else ["read-tree", body["base_tree"]]), env=env)
            if several and fault("packflat"): body["tree"] = [e for e in body["tree"] if e["type"] == "blob"]   # (the directory is made anew)
            for e in body["tree"]:
                if e["type"] == "tree": git("update-index", "--index-info", data="".join(r.replace("\t", f"\t{e['path']}/", 1) + "\n" for r in git("ls-tree", "-r", e["sha"]).split("\n")).encode(), env=env); continue
                git("update-index", "--add", "--cacheinfo", f"{e['mode']},{e['sha']},{e['path']}", env=env)
            made = git("write-tree", env=env)
            if not several: own.add(made)
            return self.say(201, {"sha": made})
        if self.command == "POST" and path == "git/commits":
            if fault("commitlost"): return self.say(502, {})
            if stays("owntree") and body["tree"] not in own: return self.say(422, {"message": "Tree SHA does not exist"})
            if len(body["parents"]) > 2 and stays("manyparents"): return self.say(422, {"message": "The parents are not valid"})
            if not here(body["tree"], *body["parents"]): return self.say(422, {"message": "Parent does not exist"})
            if any(stays("oldhead" + n) and git("rev-parse", f"refs/pull/{n}/head") in body["parents"] for n in ("11", "12", "13", "14")):
                return self.say(403, {"message": "Resource not accessible by integration"})
            text = "".join([f"tree {body['tree']}\n", *(f"parent {p}\n" for p in body["parents"]), f"author {stamp(body['author'])}\n",
                            f"committer {stamp(body['committer'])}\n\n", body["message"], "\n" if fault("newline") else ""])
            return self.say(201, {"sha": git("hash-object", "-t", "commit", "-w", "--stdin", data=text.encode())})
        if self.command == "PATCH" and path == "git/refs/heads/main":
            assert body["force"] is False
            if not fault("refhold") and (said := answer("ref")): return self.say(*said)
            if fault("refdenied"): return self.say(403, {"message": "Resource not accessible by integration"})
            if fault("reflost"): return self.say(502, {})
            if fault("reflock"): move(); return self.say(422, {"message": "Reference cannot be updated"})
            if fault("refrace"): move(); main = git("rev-parse", "refs/heads/main")
            if git("merge-base", "--is-ancestor", main, body["sha"], ok=False): return self.say(422, {"message": "Update is not a fast forward"})
            git("update-ref", "refs/heads/main", body["sha"], main)
            for n in ("11", "12", "13", "14", "15"):
                if git("merge-base", "--is-ancestor", f"refs/pull/{n}/head", "refs/heads/main", ok=False) == 0:
                    merged[n] = next(c.split()[0] for c in git("log", "--first-parent", "--format=%H %P", "main").split("\n") if git("rev-parse", f"refs/pull/{n}/head") in c.split()[2:])
            if fault("refunder"): move(); return self.say(502, {})
            if fault("refdark"): open(T + "/dark", "w").close(); return self.say(502, {})
            if fault("refhalf"): return self.say(502, {})
            return self.say(200, {"ref": "refs/heads/main", "object": {"type": "commit", "sha": body["sha"]}})
        if path == "/reset": merged.clear(); own.clear(); return self.say(200, {})
        self.say(404, {})
    do_GET = do_POST = do_PUT = do_PATCH = do
merged, own = {}, set()
def changed(a, b):
    rows = [r.split("\t") for r in git("diff-tree", "-r", "--raw", "--no-abbrev", a, b).split("\n") if r]
    return [{"filename": r[1], "status": {"A": "added", "M": "modified", "D": "removed"}[r[0].split()[4]], "sha": r[0].split()[3]} for r in rows]
def move(same=None, at=None):
    """Another writer's landing on main."""
    env = {"GIT_INDEX_FILE": T + "/move.index"}
    n = str(len(git("rev-list", "main").split()))
    git("read-tree", "main", env=env)
    blob = git("hash-object", "-w", "--stdin", data=n.encode())
    path = f"proofs/other{n}.lean"
    if same: blob, path = git("rev-parse", f"refs/pull/{same}/head:proofs/p{same}.lean"), f"proofs/p{same}.lean"
    if at and at[0] == "-": git("update-index", "--index-info", data=f"0 {'0' * 40}\t{at[1:]}\n".encode(), env=env)
    else: git("update-index", "--add", "--cacheinfo", f"100644,{blob},{at or path}", env=env)
    c = git("commit-tree", git("write-tree", env=env), "-p", "main", "-m", "[site] 1 files (claim c1)")
    git("update-ref", "refs/heads/main", c)
s = http.server.HTTPServer(("127.0.0.1", 0), H)
open(T + "/port.tmp", "w").write(str(s.server_port)); os.rename(T + "/port.tmp", T + "/port")
s.serve_forever()
P
# --- gh api, as much of it as is used.
cat > "$T/bin/gh" <<'P'
#!/usr/bin/env python3
import http.client, os, subprocess, sys
a = sys.argv[1:]
assert a.pop(0) == "api"
method, body, show, path, query = "GET", None, False, None, None
while a:
    x = a.pop(0)
    if x == "-i": show = True
    elif x == "--hostname": assert a.pop(0) == "github.com"
    elif x == "-X": method = a.pop(0)
    elif x == "--input": assert a.pop(0) == "-"; body = sys.stdin.buffer.read(); method = "POST" if method == "GET" else method
    elif x == "--jq": query = a.pop(0)
    elif x.startswith("-"): sys.exit(1)
    else: path = x
c = http.client.HTTPConnection("127.0.0.1", int(open(os.environ["T"] + "/port").read()))
c.request(method, "/" + path, body, {"Authorization": "token " + os.environ.get("GH_TOKEN", "")})
r = c.getresponse(); data = r.read()
if query and r.status < 300: data = subprocess.run(["jq", "-r", query], input=data, stdout=subprocess.PIPE).stdout
if show:
    print(f"HTTP/2.0 {r.status} x"); [print(f"{k}: {v}") for k, v in r.getheaders()]; print()
sys.stdout.flush(); sys.stdout.buffer.write(data)
if r.status >= 300: print(f"gh: secret-looking words (HTTP {r.status})", file=sys.stderr); sys.exit(1)
P
# --- Git: every push is refused ($T/push: how), and the origin has GitHub's name.
cat > "$T/bin/git" <<'P'
#!/usr/bin/env bash
[[ ! -e $T/dark || " $* " != *" ls-remote "* && " $* " != *" fetch "* ]] || exit 128
[[ $* != "-C base remote get-url origin" ]] || { echo https://github.com/o/r; exit; }
for a in "$@"; do [[ $a == push ]] || continue
  read -r how < "$T/push"; echo "$how" >> "$T/pushes"
  case $how in
    hang*)   # (GitHub takes the connection and never answers; "hangsite": a lane moves main meanwhile)
      [[ $how != hangsite ]] || "$real_git" --git-dir="$T/origin.git" update-ref refs/heads/main \
        "$("$real_git" -c user.name=t -c user.email=t@t --git-dir="$T/origin.git" commit-tree 'main^{tree}' -p main -m "[site] 1 files (claim c1)")"
      b=(); for a in "$@"; do [[ $a != origin ]] || a="http://127.0.0.1:$(< "$T/deaf")/o/r"; b+=("$a"); done
      no_proxy='*' exec "$real_git" "${b[@]}" ;;
    once) echo real > "$T/push"; echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128 ;;
    429) echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128 ;;
    late) "$real_git" "$@" > /dev/null 2>&1; echo "fatal: the remote end hung up unexpectedly" >&2; exit 128 ;;
    refs) echo " ! [remote rejected] main -> main (fatal error in commit_refs)" >&2; exit 1 ;;
    site) c=$("$real_git" -c user.name=t -c user.email=t@t --git-dir="$T/origin.git" commit-tree 'main^{tree}' -p main -m "[site] 1 files (claim c1)")
      "$real_git" --git-dir="$T/origin.git" update-ref refs/heads/main "$c"
      echo " ! [remote rejected] main -> main (fatal error in commit_refs)" >&2; exit 1 ;;
    quiet) c=$("$real_git" -c user.name=t -c user.email=t@t --git-dir="$T/origin.git" commit-tree 'main^{tree}' -p main -m "[site] 1 files (claim c1)")
      "$real_git" --git-dir="$T/origin.git" update-ref refs/heads/main "$c"; exit 124 ;;   # (no answer; timeout's own code)
    race*)   # (another writer's push wins; "racestop": the land audit's stop)
      git() { GIT_INDEX_FILE="$T/race.index" "$real_git" -c user.name=t -c user.email=t@t --git-dir="$T/origin.git" "$@"; }
      git read-tree main; f=proofs/raced.lean; [[ $how != racestop ]] || f=.github/land-audit-stop
      git update-index --add --cacheinfo "100644,$(echo race | git hash-object -w --stdin),$f"
      git update-ref refs/heads/main "$(git commit-tree "$(git write-tree)" -p main -m "[site] 1 files (claim c1)")"; unset -f git
      echo real > "$T/push" ;;   # (then this push goes out, and is refused as git does)
    rule) echo " ! [remote rejected] main (repository rule violations found)" >&2; exit 1 ;;
  esac; done
exec "$real_git" "$@"
P
chmod +x "$T/bin/gh" "$T/bin/git"
python3 "$T/server.py" & SERVER=$!
for _ in {1..50}; do [[ -s $T/port ]] && break; sleep 0.1; done

# --- main, four pull requests from an older main, and four worker slots.
git init -q --bare -b main "$O"; git init -q -b main "$T/seed"; cd "$T/seed"
mkdir -p tools .github data proofs reductions
for f in merger_spacing.sh verify_writer_head.py group_commits.py prooflen.py proved_ahead.py api_objects.py rest_merge.sh rest_merge.py api_land.py; do
  [[ ! -e $here/tools/$f ]] || cp "$here/tools/$f" tools/; done
echo '{"pairs": []}' > data/twins.json; echo 180 > .github/merger-push-gap; echo on > .github/merger-api-refs
echo "use 56 4102444800" > .github/merger-group-build   # (groups of four: tools/group_commits.py, as on the merger)
printf 'theorem t15 : True := by\n  have h : True := trivial\n  have k : True := h\n  exact k\n' > proofs/p15.lean   # (what pr15 replaces)
echo base > proofs/base.lean; echo x > reductions/x.lean
git add -A; git commit -qm base; old=$(git rev-parse HEAD)
echo two > proofs/two.lean; git add -A; git commit -qm two; START=$(git rev-parse HEAD)
git push -q "$O" main
for n in 11 12 13 14 15; do
  git checkout -q -b "pr$n" "$old"; echo "theorem t$n : True := trivial" > "proofs/p$n.lean"
  git add -A; git commit -qm "p$n"; git push -q "$O" "HEAD:refs/pull/$n/head"
done
cd "$T"
# (its own spool and locks: another run on this machine is not touched)
mkdir -p "$T/own/tools" "$T/own/data"; cp "$T/seed/data/twins.json" "$T/own/data/"; cp "$here/tools/proved_ahead.py" "$T/own/tools/"
sed "s#/tmp/oma-#$T/oma-#g" "$here/tools/git_merge.sh" > "$T/own/tools/git_merge.sh"

setup() {  # $1 the push's answer, $2 the switch's line, then faults
  git --git-dir="$O" update-ref refs/heads/main "$START"; GH_TOKEN=x "$T/bin/gh" api reset > /dev/null
  for n in 11 12 13 14 15; do git --git-dir="$O" update-ref "refs/pull/$n/head" "$(git -C seed rev-parse "pr$n")"; done
  rm -rf "$T/ws" "$T"/gm.*.log "$T"/oma-* "$T"/out.*; mkdir -p "$T/ws"
  git clone -q "$O" "$T/ws/base"
  [[ -z $2 ]] || printf '%s\n' "$2" > "$T/ws/base/.github/merger-rest-push"
  [[ -z ${LAND:-} ]] || printf '%s\n' "$LAND" > "$T/ws/base/.github/merger-api-land"
  [[ -z ${TREES:-} ]] || printf '%s\n' "$TREES" > "$T/ws/base/.github/merger-api-trees"
  [[ -z ${ONE:-} ]] || printf '%s\n' "$ONE" > "$T/ws/base/.github/merger-group-commit"
  : > "$T/trees"; : > "$T/ws/merger_out.txt"; : > "$T/calls"; : > "$T/pushes"; echo "$1" > "$T/push"; printf '%s\n' "${@:3}" > "$T/fault"
  echo $(( $(date +%s) - 1000 )) > "$T/clock"
}
far=4102444800
run() {  # the pull requests, a worker each, together; results in rc.<n> and out.<n>
  local n pids=(); began=$(date +%s)
  exec 5> "$T/oma-git-merge-main.lock"; flock 5   # (the group waits here until all are in the spool)
  for n in "$@"; do
    mkdir -p "$T/ws/work_$n"; [[ -e $T/ws/work_$n/base ]] || git clone -q "$O" "$T/ws/work_$n/base"
    # (no wait between two merges, but where the pace is what is tested)
    [[ -z ${TWINS:-} ]] || cp "$T/seed/data/twins.json" "$T/ws/work_$n/base/data/"
    [[ -n ${PACE:-} ]] || sed -i 's#^    space = 60 / .*#    space = 0#' "$T/ws/work_$n/base/tools/rest_merge.py"
    ( cd "$T/ws/work_$n" && exec 5>&- && rc=0 && env -u GIT_AUTHOR_NAME -u GIT_AUTHOR_EMAIL -u GIT_COMMITTER_NAME -u GIT_COMMITTER_EMAIL PATH="$T/bin:$PATH" GITHUB_WORKSPACE="$T/ws" OMA_WRITER_SPACING=1 MERGER_EARLY_MIN_GROUP=1 \
        MERGER_THROTTLE_PAUSE=0 MERGER_THROTTLE_RETRIES=1 OMA_REST_MERGE_PAUSE=0 OMA_WRITER_CLOCK="$T/clock" OMA_VERDICT_T0="$(date +%s)" \
        OMA_CATALOGUE_PIN="$([[ ${PIN:-} != "$n" ]] || echo "content/physics/problems/x.json=$(printf 'a%.0s' {1..40})")" \
        LAND_AUDIT_REMOTE="$([[ ${AUDIT:-} != "$n" ]] || echo "$START")" \
        GH_TOKEN=app GH_TOKEN_BASE=job GH_BIN="$T/bin/gh" OMA_CREDIT_INTENT="$T/ws/intent.$n" OMA_LOCAL_NEGOTIATE=0 \
        REPO=o/r PR="$n" HEAD_SHA="$(git -C "$T/seed" rev-parse "pr$n")" FPATH="proofs/p$n.lean" MODE="$([[ $n == 15 ]] && echo replace || echo new)" TITLE="Proof é $n" \
        timeout "${LIMIT:-100}" bash "$T/own/tools/git_merge.sh" > "$T/out.$n" 2> "$T/gm.$n.log" || rc=$?; echo "$rc" > "$T/rc.$n" ) & pids+=($!)
    # (its request is in the spool before the next worker starts: the group has the order given here, however busy the machine is)
    for _ in {1..300}; do
      [[ -z $(find "$T/oma-merge-spool/req" -type f \( -name "[0-9]*.$n.*" -o -name ".[0-9]*.$n.*.pin" \) 2>/dev/null) ]] && kill -0 "$!" 2>/dev/null || break
      sleep 0.1
    done
  done
  flock -u 5; exec 5>&-
  wait "${pids[@]}"
}
puts() { grep -c '^PUT' "$T/calls" || :; }
landed() {  # each once, as its own commit: two parents, the second its head, its one file, and the commit its worker names
  local n c
  for n in "$@"; do
    c=$(git --git-dir="$O" log --first-parent --format='%H %P %cn %s' main | grep " (#$n)\$") || fail "$what: #$n is not on main"
    [[ $(wc -l <<< "$c") == 1 ]] || fail "$what: #$n is there twice"
    read -r c _ second name _ <<< "$c"
    [[ $second == "$(git -C seed rev-parse "pr$n")" && $name == GitHub &&
       $(git --git-dir="$O" diff-tree -r --name-status "$c^1" "$c") == $'A\tproofs/p'$n.lean ]] || fail "$what: #$n's commit"
    [[ $(cat "rc.$n") == 0 && $(cat "out.$n") == "$c" ]] || fail "$what: #$n's worker said $(cat "rc.$n") $(cat "out.$n")"
  done
}
nothing() { [[ $(git --git-dir="$O" rev-parse main) == "$START" ]] || fail "$what: main moved"; }
quiet() { ! grep -rqE 'secret-looking|\bjob\b|token app|exceeded' "$T"/gm.*.log "$T/ws/merger_out.txt" || fail "$what: GitHub's words or a token in a log"; }
again() { echo $(( $(date +%s) - 1000 )) > "$T/clock"; rm -f "$T"/clock.*; rm -rf "$T"/ws/work_*; : > "$T/calls"; : > "$T/pushes"; }

for how in 429 refs; do
  what="refused push ($how)"; setup $how "on $far 8"; run 11 12 13 14; landed 11 12 13 14; quiet
  [[ $(puts) == 4 && $(wc -l < pushes) == 1 ]] || fail "$what: calls"
  ! grep '^PUT' calls | grep -qv ' job$' || fail "$what: merged with the App's token"
done
echo "ok 1 a group whose Git push is refused is merged one by one: each once, each worker with its own commit"

what="the next group"; setup 429 "on $far 8"; run 11 12; landed 11 12; again; run 13 14; landed 11 12 13 14
[[ ! -s pushes && $(puts) == 2 ]] || fail "$what: Git was asked first"
echo "ok 2 the next group goes through REST at once"

what="ref failure while a site lane moved main"; setup site "on $far 8"; run 11 12 13; landed 11 12 13
[[ $(puts) == 3 && $(wc -l < pushes) == 1 ]] && grep -q 'kind=commit-refs main=moved' ws/merger_out.txt || fail "$what"
echo "ok 2b the same when another writer moved main during the failed push: the next turn goes through REST"
what="no answer while a site lane moved main"; setup quiet "on $far 8"; run 11 12 13; landed 11 12 13
[[ $(puts) == 3 && $(wc -l < pushes) == 1 ]] && grep -q 'kind=timeout main=moved' ws/merger_out.txt || fail "$what"
echo "ok 2c the same after a push without an answer"

for line in "" off on "on 1600000000" "use $far" "on $far 0" "on $far 9" "on $far 2 x" "on $far"$'\n'"off" "ON $far"; do
  what="switch '$line'"; setup 429 "$line"; run 11
  nothing; [[ $(cat rc.11) == 3 && $(puts) == 0 ]] || fail "$what"
done
what="a rule's refusal"; setup rule "on $far 8"; run 11 12; nothing; [[ $(puts) == 0 ]] || fail "$what: went on through REST"
echo "ok 3 off without a valid switch, and after a refusal by a rule: today's answer, no merge"

what="secondary limit"; setup 429 "on $far 8" limit; run 11 12 13; nothing; quiet
[[ $(puts) == 1 && $(cat ws/rest-merge-stopped) == "on $far 8" ]] || fail "$what: asked again"
again; run 11 12; nothing; [[ $(puts) == 0 ]] || fail "$what: asked again by the next group"
echo "on $far 1" > ws/base/.github/merger-rest-push; rm ws/api-land-until; again; run 11; landed 11   # (and GitHub's minute is over)
echo "ok 4 the first limit stops it until the switch is written anew"

what="lost answer, merged"; setup 429 "on $far 8" lostafter; run 11 12 13; landed 11 12 13; [[ $(puts) == 3 ]] || fail "$what: sent again"
what="lost answer, not merged"; setup 429 "on $far 8" lostbefore; run 11 12 13
[[ $(puts) == 3 && $(cat rc.1[123] | sort | tr -d '\n') == 003 ]] || fail "$what: $(cat rc.1[123])"
echo "ok 5 a lost answer is looked for on the pull request, not sent again"

what="base modified"; setup 429 "on $far 8" base; run 11 12; landed 11 12; [[ $(puts) == 3 ]] || fail "$what"
what="main moves under a merge"; setup 429 "on $far 8" race; run 11 12 13; landed 11 12 13; [[ $(puts) == 3 ]] || fail "$what"
grep -q 'end=moved merged=1' ws/merger_out.txt || fail "$what: the series went on on an unchecked main"
echo "ok 6 main moved: the series ends, the others are built and checked again on the new main"

what="one pull request refused"; setup 429 "on $far 8" denied12; LIMIT=20 run 11 12 13; landed 11 13
[[ -e ws/rest-merge-refused/12.$(git -C seed rev-parse pr12) && $(grep -c '^PUT pulls/12' calls) == 1 ]] || fail "$what"
what="refused ones do not stay in front"; setup 429 "on $far 8" denied11 denied12 denied13; run 11 12 13 14; landed 14
[[ $(cat rc.1[123] | sort -u) == 3 && ! -e ws/rest-merge-wait ]] || fail "$what: $(cat rc.1[123])"
again; run 11 12 13; [[ $(puts) == 0 && ! -s pushes && $(cat rc.1[123] | sort -u) == 3 ]] || fail "$what: asked again"
what="two files"; setup 429 "on $far 8" two12; run 11 12 13; landed 11 13; [[ $(cat rc.12) == 3 && $(puts) == 2 ]] || fail "$what"
echo "ok 7 a pull request that GitHub refuses, or that has another file, stays out; the others land"

what="unproven"; setup 429 "on $far 8" unproven unproven unproven unproven unproven unproven; run 11
[[ $(cat rc.11) == 3 ]] || fail "$what: credited unread"
# its next review: the closed pull request, the saved intent, one credit line
later() (  # $1: the pull request
  set +e; cd "$T"; eval "$(sed -n '/^recover_late_credit() {/,/^}/p' "$here/tools/verdict_one.sh")"; on_main_line() { return 0; }   # (tests/test_credit_side_commit.sh)
  gh() { GH_TOKEN=app "$T/bin/gh" "$@"; }; export -f gh; export PATH="$T/bin:$PATH" REPO=o/r PR=$1 HEAD_SHA; HEAD_SHA=$(git -C seed rev-parse "pr$1")
  : > fault; credit_intent=$T/ws/intent.$1 CREDIT_RETRY_FILE=$T/credit_retry; rm -f credit_retry; gh api "repos/o/r/pulls/$1" > pr.json; recover_late_credit
)
later 11
[[ $(cat credit_retry) == "11 $(git -C seed rev-parse pr11) $(git --git-dir="$O" rev-parse main)" ]] || fail "$what: not credited later"
echo "ok 8 a merge that could not be read again is credited by the next review, once"

what="the same file landed first"; setup 429 "on $far 8" same11; run 11 12; landed 12
[[ $(cat rc.11) == 3 && ! -s out.11 ]] && grep -q 'end=moved merged=0 back=1 kept=1' ws/merger_out.txt || fail "$what: credited"
( set +e; cd "$T"; eval "$(sed -n '/^recover_late_credit() {/,/^}/p' "$here/tools/verdict_one.sh")"; on_main_line() { return 0; }   # (tests/test_credit_side_commit.sh)
  gh() { GH_TOKEN=app "$T/bin/gh" "$@"; }; export -f gh; export PATH="$T/bin:$PATH" REPO=o/r PR=11 HEAD_SHA; HEAD_SHA=$(git -C seed rev-parse pr11)
  credit_intent=$T/ws/intent.11 CREDIT_RETRY_FILE=$T/credit_retry; rm -f credit_retry; gh api repos/o/r/pulls/11 > pr.json; recover_late_credit )
[[ ! -e credit_retry ]] || fail "$what: credited by the next review"
echo "ok 8b an empty merge (the same file landed first) gives no credit, now or later"

what="the same head as another writer's commit"; setup 429 "on $far 8" other; run 11 12; landed 12
[[ $(cat rc.11) != 0 && ! -s out.11 ]] && grep -q 'end=moved merged=0 back=1 kept=1' ws/merger_out.txt || fail "$what: #11's worker said $(cat rc.11) $(cat out.11)"
echo "ok 8d a head that another writer landed as its own commit is not credited as this pull request's merge"

what="a pinned request in the group"; setup 429 "on $far 8"; PIN=13 LIMIT=25 run 11 12 13; landed 11 12
! grep -q 'syntax error' gm.*.log && [[ $(puts) == 2 && $(cat rc.13) != 0 ]] || fail "$what"
echo "ok 8e a pinned request waits for Git, the others are merged and their leader ends as it should"

what="with merger-api-merge on"; setup 429 "on $far 8"; echo "use 60 $far" > ws/base/.github/merger-api-merge; run 11; nothing; [[ $(puts) == 0 ]] || fail "$what"
echo "ok 8c never beside the switch merger-api-merge"

what="the pace"; setup 429 "on $far 8"; PACE=1 run 11 12 13; landed 11 12 13
(( $(cat ws/rest-merge-last) - began >= 14 )) || fail "$what: three merges in $(( $(cat ws/rest-merge-last) - began )) s"
echo "ok 9 no more merges a minute than the switch says"

# --- .github/merger-rest-goes-on: another writer's landing does not end the series
goes() { setup 429 "on $far 8" "${@:2}"; printf -- "$1" > ws/base/.github/merger-rest-goes-on; }
series() { [[ $(grep -m1 -o 'end=[a-z]* merged=[0-9]*' ws/merger_out.txt) == "$1" ]] || fail "$what: the first series said $(grep -m1 'end=' ws/merger_out.txt)"; }
what="landings before and under the merges"; goes 'on 0\n' "before11 other" "before13 other" race; run 11 12 13 14; landed 11 12 13 14; quiet
series "end=done merged=4"; [[ $(puts) == 4 && $(git --git-dir="$O" log --format=%s main | grep -c '^\[site\]') == 3 ]] || fail "$what"
echo "ok 10 with merger-rest-goes-on a series goes on over other writers' landings"
for line in '' 'off\n' 'on 61\n' 'on 5 x\n' 'on\noff\n'; do
  what="goes-on '$line'"; goes "$line" "before12 other"; run 11 12 13; landed 11 12 13; series "end=moved merged=1"
done
for path in .github/land-audit-stop -proofs/two.lean; do
  what="a landing of $path"; goes 'on 0\n' "before12 $path"; run 11 12 13; landed 11 12 13; series "end=moved merged=1"
done
echo "ok 11 without it, and over a removed file or a file outside the proofs, the series ends"
what="a step of the same problem"; goes 'on 0\n' "before11 proofs/p12.R1.H1.lean"; run 11 12 13; landed 11 12 13; series "end=done merged=2"
what="the twin's step"; sed -i 's/\[\]/[["tw", "p12"]]/' "$T/seed/data/twins.json"
goes 'on 0\n' "before11 proofs/tw.R2.H1.lean"; TWINS=1 run 11 12 13; landed 11 12 13; series "end=done merged=2"
what="the same file from another writer"; goes 'on 0\n' "before11 proofs/p12.lean"; run 11 12 13; landed 11 13
series "end=done merged=2"; [[ $(cat rc.12) != 0 && ! -s out.12 ]] && ! grep -q '^PUT pulls/12' calls || fail "$what: asked for #12"
echo "ok 12 a pull request of a problem that the landing touched is built and checked again first"
what="the lanes' time"; goes 'on 4\n'; OMA_REST_MERGE_LANES=0 run 11 12; landed 11 12
(( $(cat ws/rest-merge-last) - began >= 8 )) || fail "$what: main was not left alone"
echo "ok 13 main is left to the lanes for the seconds given"

# --- a slot is for a pull request that REST can merge, and one bad answer does not end the work
ended() { grep -m1 -o 'end=[a-z]* merged=[0-9]* back=[0-9]* kept=[0-9]*' ws/merger_out.txt; }
note15=rest-merge-git-only/15.$(git -C seed rev-parse pr15)
what="a replacement in the group"; setup 429 "on $far 8"; LIMIT=60 run 11 12 15; landed 11 12
[[ $(ended) == "end=done merged=2 back=1 kept=0" && $(cat rc.15) == 3 && -e ws/$note15 ]] || fail "$what: $(ended), rc $(cat rc.15)"
! grep -q 'pulls/15' calls && [[ $(git --git-dir="$O" rev-parse main:proofs/p15.lean) == "$(git -C seed rev-parse main:proofs/p15.lean)" ]] || fail "$what: merged by REST"
what="a replacement alone"; setup 429 "on $far 8"; LIMIT=20 run 15; nothing; [[ -s pushes && ! -e ws/$note15 && $(puts) == 0 ]] || fail "$what: its push was not tried"
echo "ok 14 a replacement gives its place back at once, noted for the queue; alone, it still asks for a push"

for word in notyet modified; do
  what="refused once ($word)"; setup 429 "on $far 8" "${word}12"; run 11 12 13; landed 11 12 13
  [[ $(puts) == 4 && $(ended) == "end=done merged=3 back=0 kept=0" && ! -e ws/rest-merge-refused ]] || fail "$what: $(puts) merges asked, $(ended)"
done
what="a real conflict"; setup 429 "on $far 8" conflict12; run 11 12 13; landed 11 13
[[ $(puts) == 3 && $(cat rc.12) == 3 && -e ws/rest-merge-refused/12.$(git -C seed rev-parse pr12) ]] || fail "$what: $(puts) merges asked"
grep -q 'answers=200:2,405:1$' gm.*.log || fail "$what: GitHub's answers are not counted"
echo "ok 15 a pull request refused while GitHub works it out is asked once more, one with a conflict is not"

what="main unread before one merge"; setup 429 "on $far 8"; printf 'unread\n%.0s' {1..5} > fault; run 11 12 13; landed 11 12 13
[[ $(ended) == "end=done merged=2 back=0 kept=1" && $(puts) == 3 && ! -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
what="main never read"; setup 429 "on $far 8"; printf 'unread\n%.0s' {1..99} > fault; LIMIT=60 run 11 12 13 14; nothing
[[ $(puts) == 0 && $(ended) == "end=wait merged=0 "* && -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
echo "ok 16 an unread main leaves one request its turn, three in a row end the series; nothing is sent on it"

what="one merge not proven"; setup 429 "on $far 8" unproven unproven unproven unproven unproven; run 11 12 13; landed 12 13
[[ $(cat rc.11) == 3 && ! -s out.11 && $(ended) == "end=moved merged=0 back=1 kept=2" && ! -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
what="three lost answers after a merge"; setup 429 "on $far 8" lost12 lost13 lost14; run 11 12 13 14; landed 11
[[ $(ended) == "end=wait merged=1 back=3 kept=0" && ! -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
what="three lost answers and no merge"; setup 429 "on $far 8" lost11 lost12 lost13; LIMIT=20 run 11 12 13 14
[[ $(ended) == "end=wait merged=0 back=3 kept=1" && -e ws/rest-merge-wait ]] || fail "$what: $(ended)"
echo "ok 17 the five minutes' pause is for a series that merged nothing"

# --- the whole group in one update of main (tools/api_land.py, switch .github/merger-api-land)
LAND="on $far"
whole() { grep -o 'whole group: [a-z-]*' ws/merger_out.txt | cut -c14- | tr '\n' ' '; }
made() { yes "$(( $(date +%s) - 60 ))" | head -n "$1" > ws/content-calls || :; echo "$(( $(date +%s) - 3700 ))" >> ws/content-calls; }   # (and one that is over)
calls_made() { awk -v t="$(( $(date +%s) - 3600 ))" '$1 > t' ws/content-calls | wc -l; }
sent() { grep -c "^$1 .* job$" calls || :; }
pulls() { git --git-dir="$O" log --first-parent --format=%s "$START..main" | grep -oE '#[0-9]+' | sort | tr -d '#\n'; }
credited() { for n in "$@"; do   # (its own commit, with its head as second parent, on main)
    [[ $(cat "rc.$n") == 0 ]] && c=$(tail -n1 "out.$n") && [[ $c =~ ^[0-9a-f]{40}$ && $(git --git-dir="$O" rev-parse "$c^2") == "$(git -C seed rev-parse "pr$n")" ]] &&
      git --git-dir="$O" merge-base --is-ancestor "$c" main || fail "$what: #$n has no commit of its own on main"; done; }

what="a group with a replacement"; setup 429 "on $far 8"; run 11 12 13 15; credited 11 12 13 15
[[ $(whole) == "landed " && $(pulls) == 11121315 && $(puts) == 0 && $(wc -l < pushes) == 1 && $(sent POST) == 8 && $(sent PATCH) == 1 ]] || fail "$what: $(whole) $(pulls)"
[[ $(git --git-dir="$O" log -1 --format='%an %cn' main) == "github-actions[bot] github-actions[bot]" && ! -e ws/rest-merge-git-only ]] || fail "$what: not the commits of a push"
[[ $(git --git-dir="$O" rev-parse main:proofs/p15.lean) == "$(git -C seed rev-parse pr15:proofs/p15.lean)" ]] || fail "$what: the shorter proof is not on main"
grep -q 'api-land' gm.*.log || fail "$what: not named in the group's line"
what="the next group"; again; run 14; credited 14; [[ $(whole) == "landed landed " && ! -s pushes ]] || fail "$what: a push first"
what="a push without an answer, and no switch for the merges one by one"; setup refs ""; run 11 12 15; credited 11 12 15
[[ $(whole) == "landed " && $(pulls) == 111215 && $(wc -l < pushes) == 1 ]] || fail "$what: $(whole)"
echo "ok 18 a refused group, replacements too, lands with one update of main, with the very commits of the push; the next one at once"

for line in "" off "on" "on 1" "on $far 8" "$(printf 'on %s\nx' "$far")"; do
  what="switch '$line'"; LAND=$line setup 429 "on $far 8"; run 11 12; [[ -z $(whole) && $(sent POST) == 0 && $(sent PATCH) == 0 && $(puts) == 2 ]] || fail "$what: used"
done
what="budget low"; setup 429 "on $far 8"; : > ws/budget_low; LIMIT=20 run 11 12; [[ -z $(whole) && $(sent POST) == 0 ]] || fail "$what: used"
what="the hour's calls"; setup 429 "on $far 8"; made 436; run 11 12; landed 11 12; [[ $(calls_made) == 438 ]] || fail "$what: $(calls_made) counted"
[[ $(whole) == "limit " && $(sent POST) == 0 && $(puts) == 2 && ! -e ws/api-land-stopped && -e ws/api-land-wait ]] || fail "$what: $(whole)"
what="the last call of the hour"; LAND="" setup 429 "on $far 8"; made 479; LIMIT=20 run 11 12; landed 11
[[ $(puts) == 1 && $(calls_made) == 480 && ! -e ws/rest-merge-stopped ]] || fail "$what: $(puts) merges asked"
what="calls asked again are counted"; setup 429 "on $far 8" treelost commitlost; run 11 12; credited 11 12; [[ $(calls_made) == 7 ]] || fail "$what: $(calls_made)"
what="nothing left for a call asked again"; setup 429 "" treelost; made 435; OMA_CONTENT_HOUR=436 LIMIT=20 run 11 12; nothing
[[ $(whole) == "limit "* && $(sent PATCH) == 0 && ! -e ws/api-land-stopped ]] || fail "$what: $(whole)"
echo "ok 19 off without a valid switch, with a low budget or once the hour's calls are made: one by one"

what="another id"; setup 429 "on $far 8" newline; run 11 12 13; landed 11 12 13
[[ $(whole) == "stop " && $(sent PATCH) == 0 && $(puts) == 3 && $(cat ws/api-land-stopped) == "$LAND" ]] || fail "$what: $(whole)"
what="main may not be updated"; setup 429 "on $far 8" refdenied; run 11 12; landed 11 12
[[ $(whole) == "stop " && $(sent PATCH) == 1 && $(puts) == 2 && -e ws/api-land-stopped ]] || fail "$what: $(whole)"
what="a limit"; setup 429 "on $far 8" gitlimit; LIMIT=20 run 11 12; nothing
[[ $(whole) == "limit " && $(sent PATCH) == 0 && $(puts) == 0 && -e ws/api-land-stopped && ! -e ws/rest-merge-stopped ]] || fail "$what: $(whole)"
what="a head that GitHub refuses"; setup 429 "on $far 8" oldhead12; run 11 12 15; credited 11 15
[[ $(whole) == "refused landed " && $(sent PATCH) == 1 && $(puts) == 0 && $(cat rc.12) == 3 && $(cat ws/rest-merge-refused/12.$(git -C seed rev-parse pr12)) == api && ! -e ws/api-land-stopped ]] || fail "$what: $(whole)"
again; echo oldhead13 > fault; run 13 14; credited 14
[[ $(whole) == "refused landed refused landed " && $(cat rc.13) == 3 && ! -e ws/api-land-stopped ]] || fail "$what: another one after a landing: $(whole)"
what="two refused in a row"; setup 429 "on $far 8" oldhead12 oldhead13; run 11 12 13 14; landed 11 13 14
[[ $(whole) == "refused refused " && $(sent PATCH) == 0 && $(cat rc.12) == 3 && $(cat ws/api-land-stopped) == "$LAND" && -z $(ls ws/rest-merge-refused) ]] || fail "$what: $(whole)"
what="the same, a push is all that is left"; setup once "" oldhead12 oldhead13; run 11 12 13 14; credited 11 13 14
[[ $(whole) == "refused refused " && $(wc -l < pushes) == 2 && $(puts) == 0 && $(cat rc.12) == 3 ]] || fail "$what: $(whole)"
echo "ok 20 another id, a refusal or a limit: main is not touched; a refused pull request goes back alone, two in a row stop the route"

what="calls without an answer"; setup 429 "on $far 8" treelost commitlost commitlost; run 11 12; credited 11 12; [[ $(whole) == "landed " && $(sent POST) == 7 ]] || fail "$what: $(whole) $(sent POST)"
what="no answer at all"; setup 429 "on $far 8" treelost treelost treelost treelost treelost treelost treelost; run 11 12; landed 11 12
[[ $(whole) == "unsent " && $(sent PATCH) == 0 && $(puts) == 2 && -e ws/api-land-wait ]] || fail "$what: $(whole)"
for word in refrace reflock; do
what="main moved before the update ($word)"; setup 429 "on $far 8" "$word"; run 11 12; credited 11 12
[[ $(whole) == "moved landed " && $(puts) == 0 && $(sent PATCH) == 2 ]] && grep -q "rebuilding at once" ws/merger_out.txt || fail "$what: $(whole)"
done
echo "ok 21 an unanswered tree or commit is asked again; main moved: built again on the new one, and landed"

what="the update's answer is lost, it landed"; setup 429 "on $far 8" refhalf; run 11 12; credited 11 12; [[ $(whole) == "landed " && $(sent PATCH) == 1 && $(puts) == 0 ]] || fail "$what: $(whole)"
what="the update was lost"; setup 429 "on $far 8" reflost; run 11 12; credited 11 12; [[ $(whole) == "landed " && $(sent PATCH) == 2 ]] || fail "$what: $(whole)"
what="lost, landed, another writer on top"; setup 429 "on $far 8" refunder; run 11 12; credited 11 12
[[ $(whole) == "lost-landed " && $(sent PATCH) == 1 && $(puts) == 0 ]] || fail "$what: $(whole)"
what="lost twice"; setup 429 "on $far 8" reflost reflost; run 11 12; landed 11 12; [[ $(whole) == "lost " && $(sent PATCH) == 2 && $(puts) == 2 ]] || fail "$what: $(whole)"
what="lost twice, no merges one by one"; setup 429 "" reflost reflost; run 11 12; credited 11 12
[[ $(whole) == "lost landed " && $(wc -l < pushes) == 1 ]] || fail "$what: $(whole)"
what="nothing is answered after the update"; setup 429 "on $far 8" refdark; run 11 12; rm "$T/dark"
[[ $(whole) == "lost " && $(puts) == 0 && $(cat rc.11 rc.12) == $'3\n3' && ! -s out.11 ]] && ! grep -q '^GET pulls' calls || fail "$what: $(whole) $(cat rc.11 rc.12)"
for n in 11 12; do
  later "$n" > /dev/null; c=$(git --git-dir="$O" log --first-parent --format='%H %s' main | grep " (#$n)\$" | cut -d' ' -f1)
  [[ $(cat credit_retry) == "$n $(git -C seed rev-parse "pr$n") $c" ]] || fail "$what: #$n is not credited by its next review"
done
echo "ok 22 an update without an answer: main says whether it landed, and each merge is credited once"

# --- the trees of several merges in one call (switch .github/merger-api-trees)
trees() { sort trees | uniq -c | awk '{printf "%s%s ", $2, $1}'; }   # ("one2 several1 ")
what="the commits without the switch"; setup 429 "on $far 8"; run 11 12 13 15; credited 11 12 13 15; [[ $(trees) == "one4 " && $(calls_made) == 9 ]] || fail "$what: $(trees)"
TREES="on $far 2"
what="two trees a call"; setup 429 "on $far 8"; run 11 12 13 15; credited 11 12 13 15
[[ $(whole) == "landed " && $(pulls) == 11121315 && $(trees) == "several2 " && $(sent POST) == 6 && $(sent PATCH) == 1 && $(puts) == 0 && $(calls_made) == 7 && ! -e ws/api-trees-stopped ]] ||
  fail "$what: $(whole) $(trees) $(calls_made)"
for n in 11 12 13 15; do c=$(tail -n1 "out.$n"); [[ $(git --git-dir="$O" diff-tree -r --name-only "$c^1" "$c") == "proofs/p$n.lean" ]] || fail "$what: #$n's commit changes another file"; done
[[ $(git --git-dir="$O" log -1 --format='%an %cn' main) == "github-actions[bot] github-actions[bot]" && $(git --git-dir="$O" ls-tree --name-only main | grep -c '^m[0-9]') == 0 ]] || fail "$what: not the commits of a push"
what="the next group"; again; : > trees; run 14; credited 14; [[ $(whole) == "landed landed " && $(trees) == "several1 " && ! -s pushes ]] || fail "$what"
what="all in one"; TREES="on $far 12" setup 429 "on $far 8"; run 11 12 13 15; credited 11 12 13 15; [[ $(trees) == "several1 " && $(calls_made) == 6 ]] || fail "$what: $(trees)"
echo "ok 23 with merger-api-trees one call makes the trees of several merges: the same commits on main, with fewer calls"

for line in on "on $far" "on $far 1" "on $far 13" "on 1600000000 6" "off $far 6" "on $far 6 x" "$(printf 'on %s 6\nx' "$far")"; do
  what="switch '$line'"; TREES=$line setup 429 "on $far 8"; run 11 12; credited 11 12; [[ $(trees) == "one2 " && $(whole) == "landed " ]] || fail "$what: $(trees)"
done
for word in "pack 422" "pack 404" packflat; do
  what="$word"; setup 429 "on $far 8" "$word"; run 11 12 13 15; credited 11 12 13 15
  [[ $(whole) == "landed " && $(trees) == "one4 several1 " && $(calls_made) == 10 && $(cat ws/api-trees-stopped) == "$TREES" && ! -e ws/api-land-stopped && ! -e ws/rest-merge-refused ]] || fail "$what: $(whole) $(trees)"
  again; : > trees; run 14; credited 14; [[ $(trees) == "one1 " ]] || fail "$what: asked again: $(trees)"
done
what="a tree known inside another one only"; setup 429 "on $far 8" owntree; run 11 12 13 15; credited 11 12 13 15
[[ $(whole) == "landed " && $(trees) == "one4 several2 " && $(cat ws/api-trees-stopped) == "$TREES" && ! -e ws/rest-merge-refused ]] || fail "$what: $(whole) $(trees)"
what="a head that GitHub refuses"; setup 429 "on $far 8" oldhead12; run 11 12 15; credited 11 15
[[ $(whole) == "refused landed " && $(cat rc.12) == 3 && ! -e ws/api-trees-stopped && ! -e ws/api-land-stopped && $(puts) == 0 ]] || fail "$what: $(whole)"
echo "ok 24 off without a valid switch; what GitHub does not take so is made one by one, in the same landing, and blames no pull request"

what="the hour's calls"; setup 429 "on $far 8"; made 433; run 11 12 13 15; credited 11 12 13 15; [[ $(whole) == "landed " && $(calls_made) == 440 ]] || fail "$what: $(whole) $(calls_made)"
what="one too many"; setup 429 "on $far 8"; made 435; run 11 12 13; landed 11 12 13; [[ $(whole) == "limit " && $(sent POST) == 0 && $(puts) == 3 ]] || fail "$what: $(whole)"
what="one by one no more fits"; setup 429 "on $far 8" "pack 422"; made 433; run 11 12 13 14; landed 11 12 13 14
[[ $(whole) == "limit " && $(sent PATCH) == 0 && $(trees) == "several1 " && $(calls_made) == 438 && ! -e ws/api-land-stopped ]] || fail "$what: $(whole) $(calls_made)"
what="a limit"; setup 429 "on $far 8" gitlimit; LIMIT=20 run 11 12; nothing; [[ $(whole) == "limit " && $(sent POST) == 1 && -e ws/api-land-stopped ]] || fail "$what: $(whole)"
for word in refrace reflost refhalf; do what="$word"; setup 429 "on $far 8" "$word"; run 11 12; credited 11 12; [[ $(pulls) == 1112 && $(puts) == 0 ]] || fail "$what: $(whole)"; done
echo "ok 25 no call above the hour's; a limit, a main that moved and a lost answer end as with a call for each tree"

# --- strict: what may follow a tree of trees that GitHub did not make
ends() {  # $1 the route's word, $2 the note, $3 the merges one by one that may follow at once: one call, main untouched by this route
  [[ $(whole) == "$1 " && $(trees) == "several1 " && $(sent POST) == 1 && $(sent PATCH) == 0 && $(cat ws/api-trees-stopped) == "$2" && $(puts) == "$3" && ! -e ws/rest-merge-refused ]] ||
    fail "$what: $(whole) $(trees) POST=$(sent POST) PUT=$(puts) note=$(cat ws/api-trees-stopped)"; }
for code in 401 403; do
  what="no access ($code)"; setup 429 "on $far 8" "pack $code"; LIMIT=20 run 11 12 13 15; nothing; ends stop "$TREES" 0
  [[ $(cat ws/api-land-stopped) == "$LAND" && -e ws/rest-merge-wait ]] || fail "$what: the route is not stopped"
done
for said in "429" "403 retry-after=900" "503 retry-after=900" "403 - You have exceeded a secondary rate limit" "422 - the endpoint has been spammed" "404 x-ratelimit-remaining=0"; do
  what="a limit ($said)"; setup 429 "on $far 8" "pack $said"; LIMIT=20 run 11 12 13 15; nothing; ends limit "$TREES" 0
  [[ $(cat ws/api-land-stopped) == "$LAND" && -s ws/api-land-until ]] || fail "$what: the route is not stopped"
done
for code in 502 500 408 409 201; do   # (201 without an id)
  what="no clear answer ($code)"; setup 429 "on $far 8" "pack $code"; run 11 12 13; landed 11 12 13; ends unsent wait 3
  [[ ! -e ws/api-land-stopped && -e ws/api-land-wait ]] || fail "$what: stopped for good"
done
what="within half an hour"; again; rm ws/api-land-wait; : > trees; run 14; credited 14; [[ $(trees) == "one1 " ]] || fail "$what: $(trees)"
what="after it"; setup 429 "on $far 8"; echo -n wait > ws/api-trees-stopped; touch -d '-31 minutes' ws/api-trees-stopped; run 11 12; credited 11 12; [[ $(trees) == "several1 " ]] || fail "$what: $(trees)"
what="another 4xx"; setup 429 "on $far 8" "pack 413"; run 11 12 13; landed 11 12 13; ends unsent "$TREES" 3
what="a later call is refused"; setup 429 "on $far 8"; printf 'late\npack 403\n' > fault; LIMIT=20 run 11 12 13 15; nothing
[[ $(whole) == "stop " && $(trees) == "several2 " && $(sent POST) == 2 && $(puts) == 0 && $(cat ws/api-trees-stopped) == "$TREES" ]] || fail "$what: $(whole) $(trees)"
what="a tree alone is refused after a plain no"; setup 429 "on $far 8" "pack 422" "single 403" "single 403" "single 403" "single 403"; LIMIT=20 run 11 12 13 15; nothing
[[ $(whole) == "stop " && $(puts) == 0 && $(sent PATCH) == 0 && ! -e ws/rest-merge-refused && $(grep -c 'POST git/commits' calls) == 0 ]] || fail "$what: $(whole)"
echo "ok 26 only a plain no to the form is followed by trees one by one; a limit, no access or no clear answer ends the landing after that one call"

what="GitHub's time to wait"; setup 429 "on $far 8" "pack 429 retry-after=900"; LIMIT=20 run 11 12; nothing
left=$(( $(cat ws/api-land-until) - $(date +%s) )); (( left > 860 && left <= 901 )) || fail "$what: $left s"
again; rm -f ws/rest-merge-wait ws/api-land-wait ws/api-land-stopped ws/api-trees-stopped; LIMIT=20 run 11 12; nothing   # (a person renewed both lines too early)
[[ $(sent POST) == 0 && $(puts) == 0 ]] || fail "$what: asked before it"
again; echo "$(( $(date +%s) - 1 ))" > ws/api-land-until; run 11 12; credited 11 12; [[ $(whole) == "limit landed " && $(puts) == 0 ]] || fail "$what: not taken up after it: $(whole)"
what="the reset time"; at=$(( $(date +%s) + 600 )); setup 429 "on $far 8" "pack 403 x-ratelimit-remaining=0,x-ratelimit-reset=$at"; LIMIT=20 run 11 12; nothing; [[ $(cat ws/api-land-until) == "$(( at + 1 ))" ]] || fail "$what"
for said in "" x 9999999999; do
  what="no time in the file ('$said')"; setup 429 "on $far 8"; printf %s "$said" > ws/api-land-until; LIMIT=20 run 11 12; nothing; again; LIMIT=20 run 11 12; nothing
  [[ $(sent POST) == 0 && $(puts) == 0 && $(grep -c 'api-land-until holds no time: no REST' ws/merger_out.txt) == 1 ]] || fail "$what: asked, or not said once"
  again; touch -d '-61 minutes' ws/api-land-until; run 11 12; credited 11 12
  [[ $(whole) == "landed " && ! -e ws/api-land-until && -e ws/api-land-until.bad && $(grep -c 'holds no time: ignored' ws/merger_out.txt) == 1 ]] || fail "$what: not ignored after an hour, or not said once: $(whole)"
done
what="a merge one by one gets the time"; LAND="" setup 429 "on $far 8" "put 403 retry-after=900"; LIMIT=20 run 11 12; nothing
[[ $(puts) == 1 && -e ws/rest-merge-stopped ]] && left=$(( $(cat ws/api-land-until) - $(date +%s) )) && (( left > 860 && left <= 901 )) || fail "$what"
echo "$LAND" > ws/base/.github/merger-api-land; again; LIMIT=20 run 13 14; nothing; [[ $(sent POST) == 0 && $(puts) == 0 ]] || fail "$what: the other route asked before it"
for trees in "" "$TREES"; do for code in 401 403; do
  what="main may not be updated ($code, trees '$trees')"; TREES=$trees setup 429 "on $far 8" "ref $code"; LIMIT=20 run 11 12
  [[ $(whole) == "stop " && $(sent PATCH) == 1 && $(cat ws/api-land-stopped) == "$LAND" ]] || fail "$what: $(whole)"
  if [[ -n $trees ]]; then nothing; [[ $(puts) == 0 && -e ws/rest-merge-wait ]]; else landed 11 12; [[ $(puts) == 2 ]]; fi || fail "$what: $(puts) merges one by one"
done; done
for said in 403 "429 retry-after=900"; do
  what="no answer to the update, then $said"; setup 429 "on $far 8"; printf 'refhold\nreflost\nref %s\n' "$said" > fault; LIMIT=20 run 11 12; nothing
  [[ $(whole) == "lost " && $(sent PATCH) == 2 && $(puts) == 0 && $(cat ws/api-land-stopped) == "$LAND" && -e ws/rest-merge-wait ]] || fail "$what: $(whole) $(puts)"
done
what="a limit while another tree waits to be asked again"
cat > race.py <<'P'
import sys, time
sys.path.insert(0, sys.argv[1])
import api_land as A
again = []
def ask(path, seconds, method, body, own):
    if body["tree"] == "0" and not again: again.append(1); return 502, b"", {}
    if body["tree"] == "2": time.sleep(0.1); return 429, b"HTTP/2 429\nretry-after: 900", {}
    return 201, b"", {"sha": "1" * 40}
A.ask, A.PAUSE = ask, 0.5
try: A.make_trees(A.Land("o/r", 60), "3" * 40, [(f"{n:040}", "1" * 40, {}, {}) for n in range(4)], list("0123"), 1, ""); print("made")
except A.End as end: print(*end.args)
P
[[ $(python3 -I race.py "$here/tools") == limit ]] || fail "$what: it does not stop the route"
echo "ok 27 nothing is sent before the time that GitHub gives, even with the lines renewed"

what="the trees one by one just fit"; setup 429 "on $far 8" "pack 422"; made 430; run 11 12 13 15; credited 11 12 13 15; [[ $(whole) == "landed " && $(calls_made) == 440 ]] || fail "$what: $(whole) $(calls_made)"
what="one short for them"; setup 429 "" "pack 422"; made 431; LIMIT=20 run 11 12 13 15; nothing; [[ $(whole) == "limit "* && $(sent POST) == 1 && $(calls_made) == 432 ]] || fail "$what: $(whole) $(calls_made)"
what="one short for a call asked again"; setup 429 "" commitlost; made 433; LIMIT=20 run 11 12 13 15; nothing; [[ $(whole) == "limit "* && $(sent PATCH) == 0 && $(calls_made) == 440 ]] || fail "$what: $(whole) $(calls_made)"
what="four threads and one call too few"; made 433   # (36 merges, 2 a call: 18 calls, 7 left)
cat > threads.py <<'P'
import os, sys, threading, time
sys.path.insert(0, sys.argv[1])
import api_land as A
sent, lock, most, now = [], threading.Lock(), [0], [0]
def ask(*a, **k):
    with lock: sent.append(open(os.environ["OMA_CONTENT_CALLS"]).read().count("\n")); now[0] += 1; most[0] = max(most[0], now[0])
    time.sleep(0.05)
    with lock: now[0] -= 1
    return 201, b"", {"sha": "1" * 40}
A.ask, A.pack = ask, lambda base, trees, files: ({}, "1" * 40)
work = A.Land("o/r", 60); work.strict = True
todo = [(f"{n:040}", "2" * 40, {}, {}) for n in range(36)]
try: A.make_trees(work, "3" * 40, todo, [[]] * 36, 2, "on 1 2"); print("made")
except A.End as end: print(*end.args, len(sent), most[0] > 1)
P
[[ $(OMA_CONTENT_CALLS="$T/ws/content-calls" OMA_API_TREES_NOTE="$T/ws/none" OMA_REST_MERGE_PAUSE=0 python3 -I threads.py "$here/tools") == "limit hour 7 True" && $(calls_made) == 440 && ! -e ws/none ]] || fail "$what: $(calls_made)"
echo "ok 28 every call is counted before it is sent, and none goes over this route's hour, four at once neither"
TREES=""

# --- .github/merger-rest-window: how long the route comes first after a refused push (absent: 15 minutes, as before)
LAND=""
window() { printf '%s\n' "$1" > ws/base/.github/merger-rest-window; }
ago() { touch -d "$1 seconds ago" ws/git-push-refused-at; }
row() { cat ws/git-push-refused-n 2>/dev/null || echo none; }
by_git() {  # each on main once, by a Git push: its worker's own commit, its head the second parent, and no merge asked of GitHub
  local n c
  for n in "$@"; do
    c=$(git --git-dir="$O" log --first-parent --format='%H %P %cn %s' main | grep " (#$n)\$") || fail "$what: #$n is not on main"
    [[ $(wc -l <<< "$c") == 1 ]] || fail "$what: #$n is there twice"
    read -r c _ second name _ <<< "$c"
    [[ $second == "$(git -C seed rev-parse "pr$n")" && $name != GitHub && $(cat "rc.$n") == 0 && $(tail -n1 "out.$n") == "$c" ]] || fail "$what: #$n's commit"
  done
  [[ $(puts) == 0 && $(cat pushes) == real ]] || fail "$what: not one Git push alone ($(puts) merges, pushes: $(tr '\n' ' ' < pushes))"
}
what="window of 3 minutes"; setup 429 "on $far 8"; window "on $far 3"; run 11; landed 11
[[ $(row) == 1 ]] && grep -q 'rest merge: push refused or unanswered, 1 in a row: this route first for 3 min' ws/merger_out.txt || fail "$what: not counted"
what="inside the 3 minutes"; again; ago 100; echo real > push; run 12; landed 11 12; [[ ! -s pushes && $(puts) == 1 ]] || fail "$what: Git was asked"
what="after the 3 minutes"; again; ago 200; run 13 14; by_git 13 14; [[ $(row) == none ]] || fail "$what: the count is still there"
echo "ok 29 merger-rest-window: after its minutes the next group is pushed with Git, once, and a push that lands ends the count"

for line in "" "on 1600000000 3" "on $far 6 3" "on $far 0" "on $far 16" "on $far 3 x" "use $far 3" "on $far 3"$'\n'"off"; do
  what="window '$line'"; setup 429 "on $far 8"; [[ -z $line ]] || window "$line"; run 11; landed 11
  ! grep -q 'this route first' ws/merger_out.txt || fail "$what: taken for a switch"
  again; ago 800; echo real > push; run 12; landed 11 12; [[ ! -s pushes ]] || fail "$what: Git was asked before the 15 minutes"
done
what="no switch, after 15 minutes"; again; ago 905; run 13; by_git 13
echo "ok 30 without a valid line: 15 minutes, as before"

what="two refused pushes in a row"; setup 429 "on $far 8"; window "on $far 3 6 15"; run 11; landed 11
again; ago 200; run 12; landed 11 12; [[ $(cat pushes) == 429 && $(row) == 2 ]] || fail "$what: the second push was not asked, or not counted ($(row))"
grep -q '2 in a row: this route first for 6 min' ws/merger_out.txt || fail "$what: not 6 minutes"
what="inside the 6 minutes"; again; ago 200; echo real > push; run 13; landed 11 12 13; [[ ! -s pushes ]] || fail "$what: Git was asked"
what="after the 6 minutes"; again; ago 400; run 14; by_git 14; [[ $(row) == none ]] || fail "$what: the count is still there"
( export GITHUB_WORKSPACE="$T/ws"; cd "$T/ws"; source "$here/tools/rest_merge.sh"
  t() { rm -f git-push-refused-n; [[ -z ${3:-} ]] || echo "$3" > git-push-refused-n; window "$2"; [[ $(rest_window) == "$1" ]] || fail "window '$2' after ${3:-no} refused: $(rest_window) minutes"; }
  window() { printf '%s\n' "$1" > base/.github/merger-rest-window; }
  t 3 "on $far 3"; t 3 "on $far 3" 9; t 3 "on $far 3 6 15" 1; t 6 "on $far 3 6 15" 2; t 15 "on $far 3 6 15" 3; t 15 "on $far 3 6 15" 50
  t 3 "on $far 3 6 15" x; t 15 "on $far 3 6 9 12" 1; t 15 "on $far 03" 1; t 15 "ON $far 3" 1
  # (the third in a row, and one an hour after the last: the count starts again)
  echo 2 > git-push-refused-n; touch -d "200 seconds ago" git-push-refused-at; git_push_refused_now; [[ $(cat git-push-refused-n) == 3 ]] || fail "third in a row: $(cat git-push-refused-n)"
  touch -d "3700 seconds ago" git-push-refused-at; git_push_refused_now; [[ $(cat git-push-refused-n) == 1 ]] || fail "an hour later: $(cat git-push-refused-n)"
  [[ -n $(find git-push-refused-at -mmin -1) ]] || fail "the time of the refused push is not written" ) || exit 1
echo "ok 31 each refused push in a row lengthens it (3, 6, 15), a push that lands or an hour without one starts again at the first"

what="window with the whole-group route"; LAND="on $far" setup 429 "on $far 8"; window "on $far 3"; run 11 12; credited 11 12
[[ $(whole) == "landed " && $(row) == 1 ]] || fail "$what: $(whole) $(row)"
again; ago 200; echo real > push; run 13 14; by_git 13 14; [[ $(sent POST) == 0 && $(sent PATCH) == 0 && $(row) == none ]] || fail "$what: the route was asked first"
echo "ok 32 the same before the whole-group route; a landing of that route does not end the count"

# --- .github/merger-api-fit: no group for the whole-group route that the hour's calls cannot land
LAND="on $far"
fits() { printf '%s\n' "$1" > ws/base/.github/merger-api-fit; }
said() { [[ $(whole) == "$1" && $(puts) == "$2" && $(sent PATCH) == "$3" ]] || fail "$what: '$(whole)' $(puts) merges one by one, $(sent PATCH) updates"; }
what="four requests, calls for three"; setup 429 "on $far 8"; fits "on $far 2"; made 433; LIMIT=20 run 11 12 13 14; credited 11 12 13; said "landed " 0 1
[[ $(pulls) == 111213 && $(wc -l < pushes) == 1 ]] || fail "$what: $(pulls), $(wc -l < pushes) pushes"
what="the fourth, in its own turn, no call left for the route"; again; run 14; landed 14; said "landed " 1 0
what="the same without the switch"; setup 429 "on $far 8"; made 433; run 11 12 13 14; landed 11 12 13 14; said "limit " 4 0
echo "ok 32b merger-api-fit: a group is cut to what the hour's calls can land, instead of landing none of it that way"

what="too few calls"; setup 429 "on $far 8"; fits "on $far 4"; window "on $far 3 6 15"; made 433; run 11 12; landed 11 12; said "" 2 0
[[ $(grep -c 'not landed\|end=' ws/merger_out.txt) == 1 && $(row) == 1 ]] || fail "$what: built for the route"
what="two refused in a row, inside the first window"; again; echo 2 > ws/git-push-refused-n; ago 100; echo real > push; run 13; landed 13; [[ ! -s pushes && $(puts) == 1 ]] || fail "$what: Git was asked"
what="two refused in a row, after the first window"; again; ago 200; run 14; by_git 14; [[ $(row) == none ]] || fail "$what: the count is still there"
what="two refused in a row, and calls enough"; setup 429 "on $far 8"; fits "on $far 4"; window "on $far 3 6 15"; echo 2 > ws/git-push-refused-n; : > ws/git-push-refused-at; ago 200
run 11 12; credited 11 12; [[ ! -s pushes ]] || fail "$what: Git was asked"; said "landed " 0 1
# While the merges one by one are paused, the route still takes what it can land, and a refused push is counted as before.
what="too few calls, one by one paused, inside the first window"; setup 429 "on $far 8"; fits "on $far 4"; window "on $far 3 6 15"; made 433; echo real > push
echo 1 > ws/git-push-refused-n; : > ws/git-push-refused-at; ago 60; : > ws/rest-merge-wait; run 11 12; credited 11 12; said "landed " 0 1; [[ ! -s pushes ]] || fail "$what: Git was asked"
what="no call left, one by one paused"; setup 429 "on $far 8"; fits "on $far 4"; window "on $far 3 6 15"; made 439; : > ws/rest-merge-wait; LIMIT=40 run 11 12; nothing
[[ $(row) != none && -e ws/git-push-refused-at ]] || fail "$what: the refused push is not counted"
echo "ok 32c with too few of them Git is asked again one step of the window earlier, never before its first; until then one by one"

what="main moved while the trees are made"; setup 429 "on $far 8" treerace; fits "on $far 2"; run 11 12; credited 11 12; said "moved landed " 0 1; [[ $(sent POST) == 6 ]] || fail "$what: $(sent POST) calls"
what="the same without the switch"; setup 429 "on $far 8" treerace; run 11 12; credited 11 12; said "moved landed " 0 1; [[ $(sent POST) == 8 ]] || fail "$what: $(sent POST) calls"
echo "ok 32d a landing that has lost main makes no commits for it"

( export GITHUB_WORKSPACE="$T/ws"; cd "$T"; source "$here/tools/rest_merge.sh"; rest_merge_on() { :; }
  f() { [[ $(api_fit || echo off) == "$1" ]] || fail "api_fit: $(api_fit || echo off), not $1 ($2)"; }
  rm -f ws/content-calls; fits "on $far 12"; f "219 12" "no call yet"; made 0; f "219 12" "one, an hour ago"; made 367; f "36 12" 367; made 415; f "12 12" 415; ! api_short || fail "12 of 12 is enough"
  made 416; f "11 12" 416; api_short || fail "11 of 12 is too few"; made 440; f "0 12" 440; made 500; f "0 12" 500
  ( rest_merge_on() { false; }; ! api_short; api_land_first() { :; }; [[ $(rest_merge_room) == 36 ]] && made 433 && [[ $(rest_merge_room) == 3 ]] ) || fail "one by one paused"
  for line in "" on "on $far" "on $far 1" "on $far 37" "on $far 012" "on 1600000000 12" "off $far 12" "on $far 12 x" "on $far 12"$'\n'"x"; do fits "$line"; f off "'$line'"; ! api_short || fail "'$line' is taken for a switch"; done
  fits "on $far 12"; echo "on $far 6" > ws/base/.github/merger-api-trees; f off "beside merger-api-trees"; rm ws/base/.github/merger-api-trees
  w() { echo "$2" > ws/git-push-refused-n; [[ $(rest_window) == "$1" ]] || fail "window after $2 refused, $3: $(rest_window)"; }
  window "on $far 3 6 15"; w 3 1 short; w 3 2 short; w 6 3 short; w 6 9 short; window "on $far 3"; w 3 5 short; rm ws/base/.github/merger-rest-window; w 15 3 "short, no window"
  window "on $far 3 6 15"; made 0; w 3 1 enough; w 6 2 enough; w 15 3 enough ) || exit 1
echo "ok 32e what fits is counted as the route counts it; any other line is off"
LAND=""

# --- .github/merger-first-answer: a push without an answer to its first request is stopped early
LAND=""
first() { printf '%s\n' "$1" > ws/base/.github/merger-first-answer; }
setup real ""
( export GITHUB_WORKSPACE="$T/ws"; source <(sed -n '/^first_answer_limit() {/,/^}/p' "$here/tools/git_merge.sh")
  t() { first "$2"; [[ $(first_answer_limit) == "$1" ]] || fail "first answer '$2': $(first_answer_limit)"; }
  t 45 "on $far 45"; t 120 "on $far 120"; for line in "" off on "on $far" "on $far 44" "on $far 121" "on $far 045" "on $far 45 x" "on 1600000000 45" "use $far 45" "on $far 45"$'\n'"off"; do t "" "$line"; done
  rm ws/base/.github/merger-first-answer; [[ -z $(first_answer_limit) ]] || fail "first answer without its file" ) || exit 1
echo "ok 33 merger-first-answer: 45 to 120 seconds, anything else is off"
sed -i 's/BASH_REMATCH\[2\] >= 45/BASH_REMATCH[2] >= 2/; s/(\[1-9\]\[0-9\]{1,2})\$/([1-9][0-9]{0,2})$/' "$T/own/tools/git_merge.sh"   # (4 seconds here)
python3 - "$T/deaf" <<'P' & DEAF=$!
import os, socket, sys
s = socket.create_server(("127.0.0.1", 0)); held = []
open(sys.argv[1] + ".tmp", "w").write(str(s.getsockname()[1])); os.rename(sys.argv[1] + ".tmp", sys.argv[1])
while True: held.append(s.accept())
P
trap 'kill "$SERVER" "$DEAF" 2>/dev/null || :; rm -rf -- "$T"' EXIT
for _ in {1..50}; do [[ -s $T/deaf ]] && break; sleep 0.1; done
stopped() { grep -c 'group push: no answer to its first request in 4 s, stopped' ws/merger_out.txt || :; }

what="no first answer"; LAND="on $far" setup hang "on $far 8"; window "on $far 3"; first "on $far 4"; run 11 12 13 14; credited 11 12 13 14
[[ $(stopped) == 1 && $(cat pushes) == hang && $(whole) == "landed " && $(row) == 1 ]] && (( $(date +%s) - began < 60 )) || fail "$what: $(stopped) $(whole) $(row) $(( $(date +%s) - began )) s"
grep -q 'rc=124 git-ms=open refs-ms=open' ws/merger_out.txt || fail "$what: not seen as unanswered"
echo "ok 34 a push without a first answer is stopped after the switch's seconds, and its group lands through the API at once"

what="no first answer, main moved, no other route"; setup hangsite ""; first "on $far 4"; LIMIT=40 run 11 12 13 14
[[ $(stopped) == 1 && $(cat pushes) == hangsite ]] || fail "$what: $(wc -l < pushes) pushes"
at=$(cat ws/git-push-cut-at); [[ $(cat clock) == "$at" ]] && (( at >= began && at <= began + 30 )) || fail "$what: the clock says $(cat clock), not $at"
echo "ok 35 the next push still waits for the whole gap from the stopped one's start"

what="a slow push that was answered"; printf '#!/bin/sh\nsleep 7\n' > "$O/hooks/pre-receive"; chmod +x "$O/hooks/pre-receive"
setup real ""; first "on $far 4"; run 11 12 13 14; rm "$O/hooks/pre-receive"; by_git 11 12 13 14
[[ $(stopped) == 0 && ! -e ws/git-push-cut-at ]] || fail "$what: stopped"
echo "ok 36 a push that GitHub answered keeps its whole time"

what="a merge alone after a stopped push and merges one by one"; setup hang "on $far 8"; first "on $far 4"; run 11 12 13 14; landed 11 12 13 14
[[ $(stopped) == 1 && $(cat pushes) == hang ]] && at=$(cat ws/git-push-cut-at) && (( $(cat clock) < at )) || fail "$what: not the case: clock $(cat clock), pushes $(cat pushes)"
echo real > push; : > pushes; main=$(git --git-dir="$O" rev-parse main); OMA_MERGE_ALONE=1 run 15
(( $(date +%s) - at < 180 )) || fail "$what: this machine is too slow to tell"
[[ $(cat rc.15) == 3 && ! -s pushes && $(git --git-dir="$O" rev-parse main) == "$main" && $(cat clock) == "$at" ]] && grep -q 'writer cooldown' gm.15.log || fail "$what: rc $(cat rc.15), pushes [$(cat pushes)], clock $(cat clock), stopped push $at"
again; echo $(( $(date +%s) - 200 )) > ws/git-push-cut-at; OMA_MERGE_ALONE=1 run 15
[[ $(cat rc.15) == 0 && $(cat pushes) == real && $(git --git-dir="$O" rev-parse main) == "$(cat out.15)" ]] || fail "$what: not merged once the gap is over: rc $(cat rc.15)"
echo "ok 37 a merge alone waits for the whole gap from the stopped push's start too"
# --- .github/merger-group-commit: one commit for the whole group
TREES="" LAND="on $far" ONE="on $far 36"
G() { git --git-dir="$O" "$@"; }
in_one() {  # these, in this order, in one commit of main's: its parents, its message, its files, and what each worker said
  local c n want body first=$1
  c=$(tail -n1 "out.$1"); [[ $c =~ ^[0-9a-f]{40}$ && $(G rev-list --first-parent "$START..main") == *"$c"* ]] || fail "$what: #$1's commit is not on main: $c"
  want="[group] $# pull requests"$'\n'
  for n in "$@"; do want+=$'\n'"Merged-PR: $n $(git -C seed rev-parse "pr$n") proofs/p$n.lean $(git -C seed rev-parse "pr$n:proofs/p$n.lean")"; done
  for n in "$@"; do [[ ${AUDIT:-} != "$n" ]] || want+=$'\n'"Land-audit: leanfast proofs/p$n.lean $START"; done
  body=$(G log -1 --format=%B "$c"); [[ $body == "$want" ]] || fail "$what: the message is [$body]"
  [[ $(G log -1 --format=%P "$c" | cut -d' ' -f2-) == "$(for n in "$@"; do git -C seed rev-parse "pr$n"; done | paste -sd' ')" ]] || fail "$what: the parents"
  [[ $(G diff-tree -r --no-renames --name-status "$c^1" "$c") == "$(for n in "$@"; do printf 'A\tproofs/p%s.lean\n' "$n"; done | sort)" ]] || fail "$what: the files"
  [[ $(G log -1 --format='%an <%ae> %cn <%ce>' "$c") == "$(printf '%s %s' "$bot" "$bot")" ]] || fail "$what: the names"
  for n in "$@"; do
    [[ $(cat "rc.$n") == 0 && $(tail -n1 "out.$n") == "$c" && $(G rev-parse "main:proofs/p$n.lean") == "$(git -C seed rev-parse "pr$n:proofs/p$n.lean")" ]] || fail "$what: #$n's worker said $(cat "rc.$n") $(cat "out.$n")"
    [[ $(G log --first-parent --format=%B "$START..main" | grep -cE "^Merged-PR: $n |\(#$n\)\$") == 1 ]] || fail "$what: #$n is there twice"
  done
}
bot="github-actions[bot] <41898282+github-actions[bot]@users.noreply.github.com>"
commits() { [[ $(G rev-list --first-parent --count "$START..main") == "$1" ]] || fail "$what: $(G rev-list --first-parent --count "$START..main") commits on main, not $1"; }

what="a push"; setup real ""; run 11 12 13 14; in_one 11 12 13 14; commits 1
[[ $(cat pushes) == real && $(sent POST) == 0 && $(puts) == 0 ]] && grep -q 'group commit: 4 merges in one push.* commits=1 ' gm.*.log || fail "$what"
what="through the API"; setup 429 "on $far 8"; run 11 12 13 14; in_one 11 12 13 14; commits 1
[[ $(whole) == "landed " && $(sent POST) == 2 && $(sent PATCH) == 1 && $(calls_made) == 3 && $(puts) == 0 ]] || fail "$what: $(whole) $(calls_made)"
what="beside merger-api-trees"; TREES="on $far 2" setup 429 "on $far 8"; run 11 12 13 14; in_one 11 12 13 14; [[ $(calls_made) == 3 && $(trees) == "one1 " ]] || fail "$what: $(calls_made) $(trees)"
echo "ok 38 merger-group-commit: one commit and one push for the group, or three calls through the API"

for push in real 429; do
  what="a replacement in the group ($push)"; setup $push "on $far 8"; run 11 15 12; in_one 11 12; credited 15; commits 2
  [[ $(G rev-parse main) == "$(tail -n1 out.15)" && $(G rev-parse main:proofs/p15.lean) == "$(git -C seed rev-parse pr15:proofs/p15.lean)" ]] || fail "$what"
  what="one alone ($push)"; setup $push "on $far 8"; run 11; credited 11; commits 1; [[ $(G log -1 --format=%s main) == "Proof é 11 (#11)" ]] || fail "$what"
  what="one new file and a replacement ($push)"; setup $push "on $far 8"; run 11 15; credited 11 15; commits 2; [[ $(pulls) == 1115 ]] || fail "$what"
  what="two at most ($push)"; ONE="on $far 2" setup $push "on $far 8"; run 11 12 13 14; in_one 11 12; in_one 13 14; commits 2
  what="two at most, three ($push)"; ONE="on $far 2" setup $push "on $far 8"; run 11 12 13; in_one 11 12; credited 13; commits 2
done
echo "ok 39 a replacement keeps its own commit in the same push; one alone has the usual form; the switch's number is kept to"

for line in "" off on "on $far" "on $far 1" "on $far 37" "on $far 036" "on 1600000000 36" "use $far 36" "on $far 36 x" "on $far 36"$'\n'"x"; do
  what="switch '$line'"; ONE=$line setup real ""; run 11 12; by_git 11 12; commits 2
  ! grep -q 'commits=' gm.*.log || fail "$what: used"
done
echo "ok 40 any other line: a commit for each, as before"

what="main moved under the push"; setup race ""; run 11 12 13; in_one 11 12 13; commits 2; [[ $(tr '\n' ' ' < pushes) == "race real " ]] && grep -q "rebuilding at once" ws/merger_out.txt || fail "$what: $(cat pushes)"
for word in refrace reflock treerace; do
  what="main moved ($word)"; setup 429 "on $far 8" $word; run 11 12 13; in_one 11 12 13; commits 2; [[ $(whole) == "moved landed " && $(puts) == 0 ]] || fail "$what: $(whole)"
done
echo "ok 41 main moved: built again on the new one, landed once"

what="the push landed, its answer is lost"; setup late "on $far 8"; run 11 12 13; in_one 11 12 13; commits 1; [[ $(cat pushes) == late && $(puts) == 0 && $(sent POST) == 0 ]] || fail "$what"
what="the update landed, its answer is lost"; setup 429 "on $far 8" refhalf; run 11 12 13; in_one 11 12 13; commits 1; [[ $(whole) == "landed " && $(sent PATCH) == 1 ]] || fail "$what: $(whole)"
what="the update was lost"; setup 429 "on $far 8" reflost; run 11 12 13; in_one 11 12 13; commits 1; [[ $(sent PATCH) == 2 && $(calls_made) == 4 ]] || fail "$what: $(calls_made)"
what="lost, landed, another writer on top"; setup 429 "on $far 8" refunder; run 11 12 13; in_one 11 12 13; commits 2; [[ $(whole) == "lost-landed " && $(puts) == 0 ]] || fail "$what: $(whole)"
what="lost twice, then one by one"; setup 429 "on $far 8" reflost reflost; run 11 12; landed 11 12; commits 2; [[ $(whole) == "lost " && $(puts) == 2 ]] || fail "$what: $(whole)"
what="an unanswered commit"; setup 429 "on $far 8" treelost commitlost; run 11 12 13; in_one 11 12 13; [[ $(calls_made) == 5 ]] || fail "$what: $(calls_made)"
echo "ok 42 a lost answer: main says whether the group's commit is there, and it is there once"

for push in real 429; do
  what="a head replaced after its review ($push)"; setup $push "on $far 8"; G update-ref refs/pull/12/head "$(git -C seed rev-parse pr15)"; LIMIT=30 run 11 12 13; in_one 11 13; commits 1
  [[ $(cat rc.12) != 0 && ! -s out.12 ]] || fail "$what: #12 said $(cat rc.12)"
  what="a file that is on main already ($push)"; setup $push "on $far 8"
  G update-ref refs/heads/main "$(git -C seed commit-tree "$(git -C seed rev-parse "$(git -C seed merge-tree --write-tree "$START" pr12 | head -n1)")" -p "$START" -m "[site] 1 files (claim c1)")" 2>/dev/null ||
    { git -C seed push -q "$O" "$(git -C seed commit-tree "$(git -C seed merge-tree --write-tree "$START" pr12 | head -n1)" -p "$START" -m "[site] 1 files (claim c1)"):refs/heads/main"; }
  run 11 12 13; in_one 11 13; commits 2; [[ $(cat rc.12) == 2 ]] && grep -q 'already on main' gm.12.log || fail "$what: #12 said $(cat rc.12)"
done
for push in real 429; do
  # (GitHub leaves such a pull request open: its old head landed, its new one is not on main)
  what="a branch that moved on after its head landed ($push)"; setup $push "on $far 8"; run 11 12 13; in_one 11 12 13; commits 1; was=$(git -C seed rev-parse pr12); main=$(G rev-parse main)
  git -C seed checkout -q pr12; echo "-- more" >> seed/proofs/p12.lean; git -C seed commit -qam later; git -C seed push -q "$O" pr12:refs/pull/12/head; echo $push > push; again; run 12 11
  [[ $(G rev-parse main) == "$main" && $(cat rc.11) == 2 && $(cat rc.12) == 2 && ! -s out.12 && ! -s pushes && $(calls_made 2>/dev/null) == "$([[ $push == real ]] && echo 0 || echo 3)" ]] && grep -q 'already on main' gm.12.log || fail "$what: $(cat rc.11) $(cat rc.12) $(calls_made)"
  git -C seed checkout -q main; git -C seed branch -qf pr12 "$was"; G update-ref refs/pull/12/head "$was"
done
echo "ok 43 a moved head or a file that is on main stays out, the others land in one commit"

what="the land audit's line"; AUDIT=12; setup real ""; run 11 12 13; in_one 11 12 13
what="its stop on main"; setup real ""; cp -r "$O" keep.git; printf 'racestop\n' > push; run 11 12 13; AUDIT="" in_one 11 13; commits 2
[[ $(cat rc.12) == 4 && ! -s out.12 && $(tr '\n' ' ' < pushes) == "racestop real " ]] || fail "$what: #12 said $(cat rc.12), $(cat pushes)"
rm -rf keep.git
what="its stop on main, through the API"; setup 429 "on $far 8" "before0 x"; run 11 12 13; in_one 11 12 13; [[ $(calls_made) == 3 ]] || fail "$what"
AUDIT=""
echo "ok 44 a checking server's accept keeps its line, and is held alone when the stop comes during the push"

what="a head that GitHub refuses"; setup 429 "on $far 8" oldhead13; run 11 12 13 14; in_one 11 12 14; commits 1
[[ $(whole) == "refused landed " && $(cat rc.13) == 3 && $(cat ws/rest-merge-refused/13.$(git -C seed rev-parse pr13)) == api && $(ls ws/rest-merge-refused | wc -l) == 1 && ! -e ws/group-commit-wait && ! -e ws/api-land-stopped ]] || fail "$what: $(whole)"
[[ $(calls_made) == 7 && $(puts) == 0 ]] || fail "$what: $(calls_made) calls"
what="the form that GitHub refuses"; setup 429 "on $far 8" manyparents; run 11 12 13 14; credited 11 12 13 14; commits 4
[[ $(whole) == "refused landed " && -e ws/group-commit-wait && ! -e ws/rest-merge-refused && ! -e ws/api-land-stopped && ! -e ws/api-land-refused ]] || fail "$what: $(whole)"
what="within the half hour"; setup real ""; : > ws/group-commit-wait; run 11 12; credited 11 12; commits 2
what="after it"; setup real ""; : > ws/group-commit-wait; touch -d '-31 minutes' ws/group-commit-wait; run 11 12; in_one 11 12
what="another id"; setup 429 "on $far 8" newline; run 11 12 13; credited 11 12 13; commits 3; [[ $(whole) == "refused landed " && -e ws/group-commit-wait ]] || fail "$what: $(whole)"
what="a push refused by a rule"; setup rule ""; run 11 12; nothing; [[ -e ws/group-commit-wait && $(cat rc.11) == 3 ]] || fail "$what"
echo "ok 45 a refused head goes back alone, the others land; a form that GitHub does not take is left for half an hour, nobody is blamed"

what="a limit"; setup 429 "on $far 8" gitlimit; LIMIT=20 run 11 12; nothing; [[ $(whole) == "limit " && $(calls_made) == 1 && $(puts) == 0 && -e ws/api-land-stopped ]] || fail "$what: $(whole)"
for code in 401 403; do
  what="no access to the tree ($code)"; setup 429 "on $far 8" "single $code"; LIMIT=20 run 11 12; nothing; [[ $(whole) == "stop " && $(calls_made) == 1 && $(puts) == 0 && -e ws/api-land-stopped ]] || fail "$what: $(whole)"
  what="main may not be updated ($code)"; setup 429 "on $far 8" "ref $code"; LIMIT=20 run 11 12; nothing; [[ $(whole) == "stop " && $(calls_made) == 3 && $(puts) == 0 ]] || fail "$what: $(whole)"
done
what="three calls left"; setup 429 ""; made 437; run 11 12 13 14; in_one 11 12 13 14; [[ $(calls_made) == 440 ]] || fail "$what: $(calls_made)"
what="two calls left"; setup 429 ""; made 438; LIMIT=20 run 11 12 13 14; nothing; [[ $(calls_made) == 438 ]] || fail "$what: $(calls_made)"
what="one by one"; LAND="" setup 429 "on $far 8"; run 11 12 13; landed 11 12 13; [[ $(puts) == 3 ]] || fail "$what"
echo "ok 46 no access or a limit ends it, the hour's calls are counted, and the merges one by one have their own commits"

( export GITHUB_WORKSPACE="$T/ws" OMA_WRITER_SPACING=1; cd "$T"; setup real ""; source "$here/tools/rest_merge.sh"
  f() { [[ $(api_fit || echo off) == "$1" ]] || fail "api_fit with one commit: $(api_fit || echo off), not $1"; }
  printf '%s\n' "on $far 12" > ws/base/.github/merger-api-fit; made 436; f "36 12"; made 437; f "36 12"; made 438; f "0 12"; made 0; f "219 12"
  OMA_WRITER_SPACING=0; made 436; f "1 12" ) || exit 1
cat > readers.py <<'P'
import sys
sys.path.insert(0, sys.argv[1])
import rest_merge as R
h, b = ["%040x" % n for n in (1, 2, 3)], ["%040x" % n for n in (7, 8, 9)]
def text(n=3, **k): return "\n".join([f"[group] {n} pull requests", "", *(f"Merged-PR: {11 + i} {h[i]} proofs/p{i}.lean {b[i]}" for i in range(3)), "Land-audit: leanfast proofs/p0.lean"])
assert R.members(text()) == [(str(11 + i), h[i], f"proofs/p{i}.lean", b[i]) for i in range(3)]
for bad in (text(2), text(4), text() + "\nMerged-PR: 1 x", text().replace(h[1], h[0]), text().replace("13", "11"), text().replace("requests", "requests (#5)"), "x (#1)", ""): assert R.members(bad) is None, bad
class Api:
    def __init__(self, **k): self.said = {"sha": "f" * 40, "parents": [{"sha": x} for x in ("e" * 40, *h)], "commit": {"message": text()}, "files": [{"filename": f"proofs/p{i}.lean", "status": "added", "sha": b[i]} for i in range(3)], **k}
    def get(self, path): return self.said
ask = lambda api, n=1, pull=12, blob=None: R.merged_as(api, "f" * 40, h[n], f"proofs/p{n}.lean", blob or b[n], pull)
assert ask(Api()) == "e" * 40
assert ask(Api(), pull=14) is False and ask(Api(), blob="a" * 40) is None and ask(Api(), pull=11) is None
assert ask(Api(parents=[{"sha": x} for x in ("e" * 40, h[1], h[0], h[2])])) is False
try: ask(Api(files=[])); raise SystemExit("read without its files")
except R.NoAnswer: pass
print("ok")
P
[[ $(python3 -I readers.py "$here/tools") == ok ]] || fail "the readers of a group's commit"
echo "ok 47 what the hour's calls can land, and the readers of the group's lines"

what="a head that is not the confirmed one"; setup real ""; rm -rf stray; git clone -q "$O" stray/base; cd stray; mkdir req
( source <(sed -n '/^stray_heads() {/,/^}/p' "$here/tools/git_merge.sh"); G="old_git -C base"; declare -A confirmed=()
  old_git() { local w; local -a words=(); for w in "$@"; do [[ $w == --no-lazy-fetch ]] || words+=("$w"); done; git "${words[@]}"; }   # (git before 2.44 does not know it)
  git -C base fetch -q origin '+refs/pull/*:refs/pull/*'; names=()
  for n in 11 12 13; do R=1.$n.1; names+=("$R"); confirmed[$R]=$(git -C base rev-parse "refs/pull/$n/head")
    printf '%s\t%s\tproofs/p%s.lean\tnew\t1\t%s\t-\n' "$n" "${confirmed[$R]}" "$n" "$(printf 'x (#%s)' "$n" | base64 -w0)" > "req/$R"; done
  MAIN=$START; python3 -I "$here/tools/group_commits.py" "$MAIN" req "${names[@]}" > gm_chain
  python3 -I "$here/tools/group_commits.py" --join "$MAIN" 36 gm_chain req > gm_results; TIP=$(tail -n1 gm_results | cut -f3); grouped=1
  stray_heads && (( ! ${#stray[@]} )) || fail "$what: ${stray[*]} of a good group"
  confirmed[1.12.1]=$(git -C base rev-parse refs/pull/15/head); stray_heads && [[ ${stray[*]} == 1.12.1 ]] || fail "$what: not seen: ${stray[*]}"
  # (its worker is gone: the commit says the file; and a chain that is not on this main is left as it is)
  rm req/1.12.1; python3 -I "$here/tools/group_commits.py" --join "$MAIN" 36 gm_chain req > again && [[ $(cut -f1,2 again) == "$(cut -f1,2 gm_results)" ]] || fail "$what: a request without its worker"
  ! python3 -I "$here/tools/group_commits.py" --join "$old" 36 gm_chain req > again 2>&1 || fail "$what: joined on another main" ) || exit 1
cd "$T"
echo "ok 48 each head of the group's commit is checked against its request's confirmed one"
LAND="" ONE=""
echo "test_rest_merge: ok"
