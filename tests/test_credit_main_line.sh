#!/usr/bin/env bash
# tools/credit.sh, default mode (verdict.yml, after a merge by hand): the merge commit that GitHub names must be on main's
# first-parent line. The real script with a real repository; GitHub's API and the site are stand-ins.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d); trap 'rm -rf -- "$work"' EXIT; cd "$work"
unset GITHUB_WORKSPACE CREDIT_RETRY_FILE CREDIT_PR CREDIT_FILES MERGE_SHA CREDIT_EXPECT_HEAD CREDIT_EXPECT_MERGE LEDGER_FILE \
  OMA_CREDIT_BATCH ACTIONS_ID_TOKEN_REQUEST_URL || :
export REPO=o/r OMA_SITE=http://site.invalid W="$work" GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
git init -q -b main origin; git -C origin config uploadpack.allowFilter true
add() { mkdir -p "origin/${1%/*}"; echo "$1" > "origin/$1"; git -C origin add -A; git -C origin commit -qm "$2"; }
add docs/base.md base; base=$(git -C origin rev-parse HEAD)
git -C origin checkout -qb h7 "$base"; add proofs/seven.lean "seven"; h7=$(git -C origin rev-parse HEAD)
git -C origin checkout -qb h8 "$base"; add proofs/eight.lean "eight"; h8=$(git -C origin rev-parse HEAD)
git -C origin checkout -qb h9 "$base"; git -C origin merge -q --no-ff -m "eight (#8)" h8; inside=$(git -C origin rev-parse HEAD)
git -C origin rm -q proofs/eight.lean; git -C origin commit -qm tidy; add proofs/nine.lean nine
git -C origin checkout -q main
git -C origin merge -q --no-ff -m "seven (#7)" h7; seven=$(git -C origin rev-parse HEAD)
git -C origin merge -q --no-ff -m "Merge pull request #9 from x/y" h9; nine=$(git -C origin rev-parse HEAD)
h9=$(git -C origin rev-parse h9)
add proofs/ten.lean "ten (#10)"; ten=$(git -C origin rev-parse HEAD)
add docs/later.md later
git clone -q --depth 1 "file://$work/origin" base; mkdir -p base/tools bin; cp "$repo/tools/credit.sh" base/tools/

cat > bin/gh <<'SH'
#!/usr/bin/env bash
set -eu
case "$2" in
  repos/o/r/pulls/*/files) cat "$W/files" ;;
  repos/o/r/pulls/*) cat "$W/pr" ;;
  repos/o/r/commits/*) c=${2##*/}
    jq -n --arg c "$c" --arg p "$(git -C "$W/origin" log -1 --format=%P "$c")" --arg m "$(git -C "$W/origin" log -1 --format=%B "$c")" \
      '{sha: $c, parents: [$p | split(" ")[] | {sha: .}], commit: {message: $m}, files: []}' ;;
  repos/o/r/compare/main...*) echo behind ;;
  *) exit 1 ;;
esac
SH
cat > bin/curl <<'SH'
#!/usr/bin/env bash
echo sent >> "$W/sent"; echo '{"ok":true}'
SH
printf '#!/bin/sh\n' > bin/sleep; chmod +x bin/*; export PATH="$work/bin:$PATH"

credit() {  # $1 number, $2 head, $3 the commit GitHub names, $4 file; prints how many credits were sent and the status
  local rc=0; : > sent
  jq -n --argjson n "$1" --arg h "$2" --arg m "$3" '{number: $n, merged: true, merge_commit_sha: $m, merged_at: "2026-12-01T00:00:00Z",
    created_at: "2026-12-01T00:00:00Z", base: {ref: "main"}, head: {sha: $h}, user: {login: "a"}, body: "", html_url: "https://github.com/o/r/pull/\($n)"}' > pr
  jq -n --arg f "$4" '[{filename: $f, status: "added"}]' > files
  bash base/tools/credit.sh "$1" > out 2> err || rc=$?
  echo "$(wc -l < sent) $rc"
}
is() { [[ $2 == "$3" ]] || { echo "FAIL: $1: $2, not $3" >&2; cat out err >&2; exit 1; }; echo "ok: $1"; }
is "a merge commit on main's line is credited" "$(credit 7 "$h7" "$seven" proofs/seven.lean)" "1 0"
is "GitHub's own merge button too" "$(credit 9 "$h9" "$nine" proofs/nine.lean)" "1 0"
is "a squash too" "$(credit 10 "$base" "$ten" proofs/ten.lean)" "1 0"
is "a commit that a branch brought along is not" "$(credit 8 "$h8" "$inside" proofs/eight.lean)" "0 1"
export CREDIT_RETRY_FILE="$work/retry"; mv origin away
sed -i "s#/origin\"#/away\"#g" bin/gh
is "the merger's own retries read nothing more" "$(credit 7 "$h7" "$seven" proofs/seven.lean)" "1 0"
unset CREDIT_RETRY_FILE
is "main cannot be read: nothing sent, and it can be tried again" "$(credit 7 "$h7" "$seven" proofs/seven.lean)" "0 1"
