#!/usr/bin/env bash
# backlog.yml "Is a merger needed?": a scheduled run that tools/merger_loop.sh would end at once is ended before it reads main.
# The step's own bash, gh stubbed. Checks: when it says none=1 (a merger with long enough left, or one more on standby) and when
# it must not (none running, its end near, started after this one, a takeover asked, GitHub silent, a run not listed); the numbers
# are the loop's; only a scheduled run asks, and the steps that read main wait for it. Run: bash tests/test_merger_need.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d) || exit 1; trap 'rm -rf "$T"' EXIT; FAILS=0
python3 -I - "$here" "$T/need.sh" <<'PY' || { echo "FAIL: the workflow"; exit 1; }
import sys, yaml
steps = yaml.safe_load(open(f"{sys.argv[1]}/.github/workflows/backlog.yml"))["jobs"]["merge"]["steps"]
ids = [s.get("id") for s in steps]; need = steps[ids.index("need")]; at = ids.index("need")
assert need["if"] == "${{ github.event_name == 'schedule' }}" and need["continue-on-error"] is True and "${{" not in need["run"]
assert not any("checkout" in s.get("uses", "") for s in steps[:at]) and ids.index("co_base") == at + 1
none = "steps.need.outputs.none != '1'"
for s in steps[at + 1:]:   # (each later step waits for it, or for a checkout that failed, or is an upload of what there is)
    assert none in s.get("if", "") or "steps.co_base.outcome == 'failure'" in s["if"] or ("upload-artifact" in s["uses"] and s["with"]["if-no-files-found"] == "ignore"), s
open(sys.argv[2], "w").write(need["run"])
PY
grep -qF '${MERGER_SECONDS:-19500} + 300 - ' "$here/tools/merger_loop.sh" && grep -qF '[ "$LEFT" -gt 4500 ]' "$here/tools/merger_loop.sh" && ! grep -q MERGER_SECONDS "$here/.github/workflows/backlog.yml" ||
  { echo "FAIL: the loop's numbers changed: the step's too"; FAILS=1; }
mkdir "$T/bin"; cat > "$T/bin/gh" <<EOF
#!/usr/bin/env bash
[[ ! -e $T/down ]] || exit 1
case "\$*" in *runs\?*) cat "$T/runs" ;; *merger_takeover*) [[ ! -e $T/no-file ]] && cat "$T/takeover" ;; *) exit 1 ;; esac
EOF
chmod +x "$T/bin/gh"; NOW=$(date +%s); echo 1 > "$T/takeover"
ago() { date -u -d "@$(( NOW - $1 ))" +%FT%TZ; }
t() { # <none or go> <what> <seconds since each run started; this one's first, "-": not listed>
  local want=$1 what=$2 n=100 s got; shift 2; : > "$T/runs"; : > "$T/gho"
  for s in "$@"; do [[ $s == - ]] || printf '%s\t%s\n' "$n" "$(ago "$s")" >> "$T/runs"; n=$((n + 1)); done
  PATH="$T/bin:$PATH" GITHUB_RUN_ID=100 REPO=o/r GITHUB_OUTPUT="$T/gho" bash -e "$T/need.sh" > "$T/out" 2>&1 || { echo "FAIL: $what: exit $?"; FAILS=1; }
  got=go; ! grep -qx none=1 "$T/gho" || got=none
  [[ $got == "$want" ]] || { echo "FAIL: $what: $got ($(cat "$T/out"))"; FAILS=1; }
}
t none "a merger two hours in" 10 7200
t go "none running" 10
t go "its end within 85 minutes: this one may be its standby" 10 14800
t none "85 minutes left and a little" 10 14600
t none "one near its end, another on standby" 10 18000 4000
t go "past its end, whatever waits" 10 20000 4000
t go "the other started after this one" 10 5
t go "this run not listed" - 7200
echo $(( NOW - 3600 )) > "$T/takeover"; t go "a takeover asked since it started" 10 7200; t none "a takeover it already is" 10 3000; echo 1 > "$T/takeover"
touch "$T/no-file"; t go "the takeover file not read" 10 7200; rm "$T/no-file"
touch "$T/down"; t go "GitHub silent" 10 7200
(( FAILS )) && { echo "test_merger_need: failures"; exit 1; }
echo "test_merger_need: all passed"
