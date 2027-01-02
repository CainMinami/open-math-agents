#!/usr/bin/env bash
# A merge commit that only came to main inside another pull request's branch is no landing, whatever it says.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd); work=$(mktemp -d); trap 'rm -rf -- "$work"' EXIT; cd "$work"
unset GITHUB_WORKSPACE OMA_ORDER_MODE OMA_ORDER_TICKET
bot='41898282+github-actions[bot]@users.noreply.github.com'
G=(git -C r -c user.name='github-actions[bot]' -c "user.email=$bot")
git init -q --template= -b main r; mkdir r/proofs; echo b > r/proofs/b.lean; "${G[@]}" add .; GIT_COMMITTER_DATE=2026-01-01T00:00:00Z "${G[@]}" commit -qm base; base=$(git -C r rev-parse HEAD)
"${G[@]}" checkout -q -b n; echo n > r/proofs/n.lean; "${G[@]}" add .; "${G[@]}" commit -qm n; export HEAD_SHA=$(git -C r rev-parse HEAD)
"${G[@]}" checkout -q -b x "$base"; "${G[@]}" merge -q --no-ff -m 'n (#7)' n; inner=$(git -C r rev-parse HEAD)
"${G[@]}" rm -q proofs/n.lean; mkdir -p r/proofs; echo x > r/proofs/x.lean; "${G[@]}" add .; "${G[@]}" commit -qm x
"${G[@]}" checkout -q main; "${G[@]}" merge -q --no-ff -m 'x (#8)' x; side=$(git -C r rev-parse HEAD)          # only x lands
"${G[@]}" checkout -q -b own "$base"; "${G[@]}" merge -q --no-ff -m 'n (#7)' n; own=$(git -C r rev-parse HEAD)   # or n lands itself
echo z > r/proofs/z.lean; "${G[@]}" add .; "${G[@]}" commit -qm 'z (#9)'; "${G[@]}" checkout -q main
commit() {  # as GitHub shows it: it takes the login from the e-mail
  git -C r log -1 --format='%H%x09%P%x09%cI%x09%s' "$1" | jq -R --argjson f "$(git -C r diff-tree -r --no-renames --raw --no-abbrev "$1^1" "$1" 2>/dev/null | jq -Rn '[inputs | split("\t") as [$m, $p] | ($m | split(" ")) as $w | {filename: $p, status: (if $w[4] == "A" then "added" else "modified" end), sha: $w[3]}]')" '
    split("\t") as [$h, $p, $d, $s] | {sha: $h, committer: {login: "github-actions[bot]"}, parents: [$p | split(" ")[] | select(. != "") | {sha: .}], commit: {message: $s, committer: {date: $d}}, files: $f}'
}
gh() {
  case $* in
    *repos/o/r/pulls/7*) cat "$W/pr" ;;
    *"repos/o/r/commits?sha="*) [[ ! -e $W/down ]] && cat "$W/line" ;;
    *repos/o/r/commits/*) cat "$W/commit" ;;
    *) return 1 ;;
  esac
}
export -f gh; export W=$work REPO=o/r GH_GET_PAUSE=0 CREDIT_RETRY_FILE=$work/credit_retry.txt OMA_ORDER_ROW=$work/rows/99.1
mkdir -p artifact rows/.credit; echo 7 > artifact/pr.txt; echo '{"verdict":"accepted"}' > artifact/verdict.json
printf '7\t%s\tproofs/n.lean\t%s\n' "$HEAD_SHA" "$(git -C r rev-parse n:proofs/n.lean)" > rows/.credit/99.1
try() {  # $1 main's tip, $2 the merge commit GitHub names, $3 exit, $4 records wanted, $5 what
  local rc=0
  jq -nc --arg h "$HEAD_SHA" --arg m "$2" --arg at "$(date -u -d "${ago:-10 minutes ago}" +%Y-%m-%dT%H:%M:%SZ)" '{number: 7, state: "closed", base: {ref: "main"}, head: {sha: $h}, merged: true, merged_at: $at, merge_commit_sha: $m, changed_files: 1}' > pr
  commit "$2" > commit; for c in $(git -C r rev-list "$1"); do commit "$c"; done | jq -s . > line; : > "$CREDIT_RETRY_FILE"
  bash "$repo/tools/verdict_one.sh" > log 2>&1 || rc=$?
  [[ $rc == "$3" && $(wc -l < "$CREDIT_RETRY_FILE") == "$4" ]] || { echo "FAILED: $5: exit $rc, $(wc -l < "$CREDIT_RETRY_FILE") records" >&2; tail -3 log >&2; exit 1; }
  echo "ok: $5"
}
try "$side" "$inner" 0 0 "a commit that another branch brought along is not its landing"
ago=now try "$side" "$inner" 1 0 "nothing on main since the merge: asked again"
try own "$own" 0 1 "its own landing on main is credited late"
touch down; try own "$own" 1 0 "main's line cannot be read: asked again"; rm down
