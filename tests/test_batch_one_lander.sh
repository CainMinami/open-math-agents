#!/usr/bin/env bash
# 2 Jan: one lander (BATCH_ONE_LANDER in .github/batch-loop-order, off by default; tools/batch_lib.sh ol_*, tools/batch_pr.sh
# handed_look, land_group, --lander, --land-group's BATCH_LAND_HAND and BATCH_LAND_FOUND). Offline, on local
# repositories: an origin, a clone for each shard and for the lander's job, the real functions, real pushes. What must
# hold: never two landers (the lease ends; a lander that lost it cannot move main); a lander or a shard that is lost
# leaves every group safe; at the landing every head, the site's reservation, the filing order across shards and what
# each plan read (the flags, the files) are checked again on main as read then; a push whose answer was lost is looked
# up before anything is sent again; a group is reported once; with the switch off nothing changes, and turning it off
# while groups wait loses none of them.
set -uo pipefail
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf -- "$fx"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }; ok() { echo "ok: $*"; }
source "$here/tools/batch_lib.sh" 2>/dev/null || { echo "cannot source batch_lib.sh" >&2; exit 2; }
for f in ol_on ol_ls ol_lock_take ol_hand ol_found ol_chain ol_ws ol_cycle ol_lander group_rebase group_open_same group_took_late; do
  declare -F "$f" > /dev/null || { echo "$f is missing" >&2; exit 2; }
done
eval "$(sed -n '/^    handed_look() {/,/^    }/p;/^    land_group() {/,/^    }/p' "$here/tools/batch_pr.sh" | sed 's/^    //')"
declare -F handed_look > /dev/null && declare -F land_group > /dev/null || { echo "the loop's functions were not found" >&2; exit 2; }
# --- the world around them: no merger, no gap, no publisher; GitHub's pull requests from files; a clock that can be ahead
mkdir -p "$fx/bin"; export PRDIR="$fx/pr" REPO=o/r
printf '#!/bin/sh\ncat "$PRDIR/${2##*/}.json"\n' > "$fx/bin/gh"; chmod +x "$fx/bin/gh"; PATH="$fx/bin:$PATH"
merger_yield_for() { echo 0; }; gap_wait_for() { echo 0; }; merger_push_ok() { return 0; }; publisher_lanes_on() { return 1; }
sleep() { :; }
date() { if [[ ${1:-} == +%s && -n ${SKEW:-} ]]; then echo $(( $(command date +%s) + SKEW )); else command date "$@"; fi; }
# (the site's reservation: RES_LOST names a reserved path; HOOK runs right before the lander's push)
reserve_before_push() { RESERVE_LOST=${RES_LOST:-}; [[ -z ${HOOK:-} ]] || eval "$HOOK"; [[ -z $RESERVE_LOST ]]; }
declare -A H=() P=() C=()
head_pr() {  # $1 number, $2 path, $3 content: a pull request open on the origin at a head that adds that file
  ( cd "$fx/s" && git checkout -q main && git checkout -q -B "h$1" && mkdir -p "$(dirname "$2")" && echo "$3" > "$2" && git add -A &&
    git commit -qm "h$1" && git push -q -f "file://$fx/o.git" "HEAD:refs/pull/$1/head" && git checkout -q main ) 2>/dev/null
  H[$1]=$(git -C "$fx/s" rev-parse "h$1"); P[$1]=$2; C[$1]=$3
  printf '{"state":"open","head":{"sha":"%s"},"base":{"ref":"main"}}\n' "${H[$1]}" > "$PRDIR/$1.json"
}
head_mode() {  # $1 number, $2 path, $3 content, $4 mode: a pull request whose head adds that file with that mode
  local b idx t c; b=$(printf '%s\n' "$3" | git -C "$fx/s" hash-object -w --stdin); idx=$(mktemp)
  GIT_INDEX_FILE=$idx git -C "$fx/s" read-tree main; GIT_INDEX_FILE=$idx git -C "$fx/s" update-index --add --cacheinfo "$4,$b,$2"
  t=$(GIT_INDEX_FILE=$idx git -C "$fx/s" write-tree); rm -f "$idx"; c=$(git -C "$fx/s" commit-tree "$t" -p main -m "h$1")
  git -C "$fx/s" push -q -f "file://$fx/o.git" "$c:refs/pull/$1/head" 2>/dev/null; H[$1]=$c; P[$1]=$2; C[$1]=$3
  printf '{"state":"open","head":{"sha":"%s"},"base":{"ref":"main"}}\n' "$c" > "$PRDIR/$1.json"
}
world() {  # a fresh origin (the switch on, on main), pull requests 7, 8 and 9 (9 files the same proof as 7), the clones
  local w
  rm -rf "$fx/o.git" "$fx/s" "$fx"/w[0-9]* "$fx"/bc* "$PRDIR" "$fx/calls" "$fx/log" "$fx/lout"; mkdir -p "$PRDIR"
  git init -q --bare -b main "$fx/o.git"; git init -q -b main "$fx/s"
  ( cd "$fx/s" && mkdir -p statements proofs content .github && echo s1 > statements/a.lean && echo o1 > proofs/old.lean && echo '{}' > content/open_review.json &&
    printf '# order\nBATCH_ONE_LANDER 1   # on\n' > .github/batch-loop-order && git add -A && git commit -qm base && git push -q "file://$fx/o.git" main ) 2>/dev/null
  head_pr 7 proofs/a.lean p7; head_pr 8 statements/c.lean s8; head_pr 9 proofs/a.lean p9; head_pr 5 proofs/e.lean p5
  # (11: a file no batch may land; 12: a changed proof, which one may; 13: a changed statement, which none may)
  head_pr 11 tools/lint.py x; head_pr 12 proofs/old.lean o2; head_pr 13 statements/a.lean s2
  # (10 files the same proof as 5; 14: a proof as an executable file; 15: a proof as a symbolic link)
  head_pr 10 proofs/e.lean p10; head_mode 14 proofs/x.lean p14 100755; head_mode 15 proofs/l.lean p15 120000
  for w in w0 w1 w2 w3; do
    git clone -q "file://$fx/o.git" "$fx/$w" 2>/dev/null
    git -C "$fx/$w" fetch -q origin '+refs/heads/main:refs/batch/main' '+refs/pull/*/head:refs/batch/open/*' 2>/dev/null
  done
  M0=$(git -C "$fx/o.git" rev-parse refs/heads/main)
  WS=$fx/w0; ol_ws || fail "the lander's clone was not made"; LWS=$WS
  OL_MINE=""; OL_END=0; OL_PEND=""; OL_REFUSED=0; tried=(); yield_waits=0; gap_waits=0; land_yield_t0=0; GMR_TIP=""
  unset SKEW HOOK RES_LOST
}
shard() { WS=$fx/w$1; BC=$fx/bc$1; }
mkcommit() {  # $1 parent, $2 head, $3 path, $4 content, $5 message[, $6 mode]: a [batch] commit as batch_commit makes it
  local idx tree b; idx=$(mktemp); b=$(printf '%s\n' "$4" | git -C "$WS" hash-object -w --stdin)
  GIT_INDEX_FILE=$idx git -C "$WS" read-tree "$1"; GIT_INDEX_FILE=$idx git -C "$WS" update-index --add --cacheinfo "${6:-100644},$b,$3"
  tree=$(GIT_INDEX_FILE=$idx git -C "$WS" write-tree); rm -f "$idx"
  git -C "$WS" -c user.name=bot -c user.email=b@x commit-tree "$tree" -p "$1" -p "$2" -m "$5"
}
plan() {  # $1 shard, $2 id, then pull requests: their chain planned on main as the shard reads it now, and its record
  local s=$1 id=$2 n c base rec=(); shift 2; shard "$s"
  git -C "$WS" fetch -q origin '+refs/heads/main:refs/batch/main' '+refs/pull/*/head:refs/batch/open/*' 2>/dev/null
  base=$(git -C "$WS" rev-parse refs/batch/main); TIP=$base
  for n in "$@"; do c=$(mkcommit "$TIP" "${H[$n]}" "${P[$n]}" "${C[$n]}" "[batch] 1 files from @u$n (#$n)"); rec+=("$n $c ${H[$n]}"); TIP=$c; done
  { echo "$base $TIP $(command date +%s)"; printf '%s\n' "${rec[@]}"; } > "$BC.ol.hand.$id"
}
hand() { plan "$@"; ol_hand "$TIP" "$2" 2>/dev/null; }                 # ... handed over (only while a lease is listed)
put() { plan "$@"; _sob_push "$TIP:$OL_NS/q/$2" 2>/dev/null; }            # ... its tag pushed whatever is listed
ID() { echo "$(command date +%s)-$1-1-$2"; }
lc() { WS=$LWS; BC=$fx/bc0.lander; LRC=0; ol_cycle >> "$fx/lout" 2>> "$fx/log" || LRC=$?; }   # one look of the lander: LRC
om() { git -C "$fx/o.git" rev-parse refs/heads/main; }
tags() { git -C "$fx/o.git" for-each-ref --format='%(refname)' "$OL_NS/$1" | sed "s#^$OL_NS/##" | tr '\n' ' '; }
line() { git -C "$fx/o.git" log --first-parent --reverse --format=%s "$M0..refs/heads/main" | sed -E 's/.*\(#([0-9]+)\)$/\1/' | tr '\n' ' '; }
move() {  # main moves on the origin: $1 path, $2 content
  ( cd "$fx/s" && git pull -q "file://$fx/o.git" main && mkdir -p "$(dirname "$1")" && echo "$2" > "$1" && git add -A && git commit -qm "move $1" &&
    git push -q "file://$fx/o.git" main ) 2>/dev/null
}
bash() { echo "FOUND=${BATCH_LAND_FOUND-unset} ${*:2}" >> "$fx/calls"; }   # (the loop's report of a group it found on main)
look() {  # $1 shard, $2 "now" or "": the loop's look at the groups it handed over
  shard "$1"; handed_look $2 2>> "$fx/log"
}
newshard() { handed=("$@"); handed_ns=(); group=(); group_since=0; ol_looked=0; unset ol_backs; declare -gA ol_backs=(); }
export BATCH_ONE_LANDER=1

# --- 1. the switch, read on main
world; shard 1
ol_on "$M0" && ok "1: BATCH_ONE_LANDER 1 on main: on" || fail "1: the switch is not read"
move .github/batch-loop-order "# order"; git -C "$WS" fetch -q origin '+refs/heads/main:refs/batch/main' 2>/dev/null
rc=0; ol_on refs/batch/main || rc=$?; (( rc == 1 )) && ok "1: the line gone from main: off" || fail "1: off is $rc"
rc=0; ol_on 0000000000000000000000000000000000000001 || rc=$?; (( rc == 2 )) && ok "1: a main that cannot be read is neither (not off)" || fail "1: unread is $rc"
! grep -qE '^BATCH_ONE_LANDER[[:space:]]' "$here/.github/batch-loop-order" && ok "1: .github/batch-loop-order does not set it: off" || fail "1: the switch is set in the repository"

# --- 2. two shards hand over, one push lands both, oldest filing first; the shards report once
world
hand 2 "$(ID 2 1)" 8 && fail "2: handed over with no lander's lease listed"
lc; (( LRC == 3 )) && [[ -n $OL_MINE && $(tags lock) == "lock " && $(tags 'alive/*') == "alive/$OL_END " ]] && ok "2: the lander takes the lease: one lock, its end named" || fail "2: lease: $LRC $(tags '')"
id8=$(ID 2 1); hand 2 "$id8" 8 || fail "2: #8 not handed over"
id7=$(ID 1 1); hand 1 "$id7" 7 || fail "2: #7 not handed over"
rm -rf "$fx/w2"   # (shard 2 is lost: nothing of its state is needed to land its group)
before=$OL_MINE; lc
(( LRC == 0 )) && [[ $(line) == "7 8 " && -z $(tags 'q/*') ]] && ok "2: one push lands both groups, #7 before #8 (handed over after it), their tags gone with it" || fail "2: $LRC line=$(line) tags=$(tags 'q/*') $(tail -n 3 "$fx/log")"
[[ $OL_MINE != "$before" && $(git -C "$fx/o.git" rev-parse "$OL_NS/lock") == "$OL_MINE" && $(tags 'alive/*') == "alive/$OL_END " ]] && ok "2: the same push renewed the lease" || fail "2: lease after the push: $(tags '')"
[[ $(git -C "$fx/o.git" rev-parse "refs/heads/main^2") == "${H[8]}" && $(git -C "$fx/o.git" rev-parse "refs/heads/main^1^2") == "${H[7]}" && $(git -C "$fx/o.git" show refs/heads/main:proofs/a.lean) == p7 ]] &&
  ok "2: each landing keeps its pull request's head as second parent, and its file" || fail "2: parents"
newshard "$id7"; ol_looked=$(command date +%s); look 1 ""
c7=$(git -C "$fx/o.git" rev-parse "refs/heads/main^1")
[[ ${#handed[@]} -eq 1 && ! -e $fx/calls ]] && ok "2: the shard's main is older and no listing is due: it waits, nothing reported" || fail "2: early look: ${handed[*]} $(cat "$fx/calls" 2>/dev/null)"
ol_looked=0; BATCH_LANDER_LOOK=0 look 1 ""
[[ ${#handed[@]} -eq 0 && $(<"$fx/calls") == "FOUND=7:$c7 --land-group 7" && ${#group[@]} -eq 0 && ! -e $fx/bc1.ol.hand.$id7 ]] &&
  ok "2: its tag gone, main read: found by its head, credited and reported as landed" || fail "2: found: $(cat "$fx/calls" 2>/dev/null) handed=${handed[*]} group=${group[*]}"
look 1 now; look 1 ""; [[ $(wc -l < "$fx/calls") -eq 1 ]] && ok "2: reported once, however often it is looked at" || fail "2: reported $(wc -l < "$fx/calls") times"
lc; m=$(om); lc; [[ $LRC == 1 && $(om) == "$m" ]] && ok "2: an empty queue: nothing pushed" || fail "2: idle: $LRC"

# --- 3. main moved since the plans: an unrelated file, then a review file (the flags: the plan is void, back to its shard)
world; lc
id7=$(ID 1 1); hand 1 "$id7" 7 || fail "3: not handed"; t7=$TIP
move proofs/other.lean x; lc
(( LRC == 0 )) && [[ $(line) == "move proofs/other.lean 7 " && $(om) != "$t7" ]] && ok "3: main moved, nothing the plan read: the chain made again on it and landed" || fail "3: $LRC $(line)"
newshard "$id7"; look 1 now
[[ $(<"$fx/calls") == "FOUND=7:$(om) --land-group 7" ]] && ok "3: found on main under its new commit" || fail "3: $(cat "$fx/calls" 2>/dev/null)"
id8=$(ID 2 1); hand 2 "$id8" 8 || fail "3: not handed"
move content/open_review.json '{"flagged":{"c":1}}'; m=$(om); lc
[[ $(om) == "$m" && -z $(tags 'q/*') ]] && grep -q "main touched what the plan of q/$id8 read" "$fx/log" && ok "3: a review file changed: not landed, its tag given back" || fail "3: void: $(tags 'q/*') $(tail -n 2 "$fx/log")"
rm -f "$fx/calls"; newshard "$id8"; look 2 now
[[ ! -e $fx/calls && ${group[*]} == 8 && ${#handed[@]} -eq 0 && ${ol_backs[8]} -eq 1 ]] && ok "3: its shard reads main, does not find it: back in its group, planned again there (where the flags are read)" || fail "3: back: group=${group[*]} $(cat "$fx/calls" 2>/dev/null)"

# --- 4. at the landing: a head that moved, a path the site reserved, the filing order across shards
world; lc
id7=$(ID 1 1); hand 1 "$id7" 7; id8=$(ID 2 1); hand 2 "$id8" 8
printf '{"state":"open","head":{"sha":"%040d"},"base":{"ref":"main"}}\n' 1 > "$PRDIR/8.json"
m=$(om); lc; [[ $(om) == "$m" && $(tags 'q/*') == "q/$id7 " ]] && ok "4: #8 was pushed again since its check: nothing pushed, its group alone goes back" || fail "4: head moved: $(tags 'q/*')"
RES_LOST=$'proofs/a.lean\tsite'; lc; [[ $(om) == "$m" && -z $(tags 'q/*') ]] && ok "4: a path held by a receipt waiting to land: not pushed, its group goes back" || fail "4: reserved: $(tags 'q/*') $(line)"
unset RES_LOST
id9=$(ID 2 2); hand 2 "$id9" 9; id7=$(ID 1 2); hand 1 "$id7" 7; lc
[[ $(line) == "7 " && $(tags 'q/*') == "q/$id9 " ]] && ok "4: #7 and #9 file the same proof: the older filing lands, the other stays out of that push" || fail "4: order: $(line) / $(tags 'q/*')"
lc; [[ $(line) == "7 " && -z $(tags 'q/*') ]] && ok "4: then main holds the file #9 planned: its plan is void, back to its shard (which turns the file away)" || fail "4: after: $(line) / $(tags 'q/*')"

# --- 5. tags that are no checked chain, or too old: never landed
world; lc; shard 3
x=$(git -C "$WS" commit-tree "$(git -C "$WS" rev-parse "$M0^{tree}")" -p "$M0" -m "[batch] 1 files from @x (#7)"); _sob_push "$x:$OL_NS/q/$(ID 3 1)" 2>/dev/null
y=$(mkcommit "$M0" "${H[7]}" proofs/a.lean forged "[batch] 1 files from @x (#7)"); _sob_push "$y:$OL_NS/q/$(ID 3 2)" 2>/dev/null
z=$(mkcommit "$M0" "${H[7]}" proofs/a.lean p7 "merge 7"); _sob_push "$z:$OL_NS/q/$(ID 3 3)" 2>/dev/null
put 3 "$(( $(command date +%s) - 4 * 3600 ))-3-1-4" 8; put 3 "Bad_Name" 8
m=$(om); lc
[[ $(om) == "$m" && -z $(tags 'q/*') ]] && ok "5: one parent, a file that is not its head's, another subject, an old tag, a bad name: none landed, all deleted" || fail "5: $(line) / $(tags 'q/*')"

# --- 6. a push whose answer was lost: looked up before anything is sent again
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7
timeout() { command timeout "$@"; local rc=$?; if [[ -n ${LOSE:-} && " $* " == *" push "* && " $* " == *"refs/heads/main"* ]]; then echo "fatal: the remote end hung up"; return 1; fi; return $rc; }
LOSE=1; before=$OL_MINE; lc; unset LOSE
[[ $LRC == 3 && $OL_REFUSED == 1 && $(line) == "7 " && $OL_MINE == "$before" ]] && ok "6: GitHub took the push and the answer was lost: the lander believes it was refused" || fail "6: lost: $LRC $(line)"
m=$(om); lc
[[ $LRC == 0 && $(om) == "$m" && $OL_MINE == "$(git -C "$fx/o.git" rev-parse "$OL_NS/lock")" && ${#tried[@]} -eq 0 ]] && grep -q 'a push tried before is on main' "$fx/log" &&
  [[ $OL_REFUSED == 0 ]] && ok "6: at its next look it is found on main: nothing is sent again, the lease it renewed is known as its own, no refusal is counted" || fail "6: late: $LRC $(line)"
unset -f timeout

# --- 7. never two landers
world; lc; a=$OL_MINE
( OL_MINE=""; WS=$fx/w3; BC=$fx/bc3; ol_ls && ! ol_lock_take "$BC.ol.ls" ) && [[ $(git -C "$fx/o.git" rev-parse "$OL_NS/lock") == "$a" ]] && ok "7: a second lander finds the lease held: it takes nothing" || fail "7: taken twice"
id7=$(ID 1 1); hand 1 "$id7" 7
# (the first lander is slow: right before its push, its lease's time is over for the second one, which takes it)
HOOK='( SKEW=3000; OL_MINE=""; WS=$fx/w3; BC=$fx/bc3; ol_ls && ol_lock_take "$BC.ol.ls" ) || fail "7: an ended lease was not taken"'
m=$(om); lc; unset HOOK
[[ $(om) == "$m" && $(tags 'q/*') == "q/$id7 " && $(git -C "$fx/o.git" rev-parse "$OL_NS/lock") != "$a" ]] && ok "7: the lander that lost its lease cannot move main: its whole push is refused" || fail "7: pushed without the lease: $(line)"
lc; [[ $(om) == "$m" && -z $OL_MINE ]] && grep -q 'its lease was taken by another lander' "$fx/log" && ok "7: at its next look it knows, and pushes nothing while the other's lease runs" || fail "7: after losing: $LRC mine=$OL_MINE"
# two landers see no lease and both try to take it: one does
world
( WS=$fx/w3; BC=$fx/bc3; OL_MINE=""; ol_ls; ol_lock_specs "$BC.ol.ls"; printf '%s\n' "${OL_PUSH[@]}" > "$fx/b.push" )
WS=$LWS; BC=$fx/bc0.lander; ol_ls; ol_lock_take "$BC.ol.ls" || fail "7: the first did not take the free lease"
( WS=$fx/w3; mapfile -t p < "$fx/b.push"; ! _sob_push --atomic "${p[@]}" 2>/dev/null ) && [[ $(tags 'alive/*') == "alive/$OL_END " ]] && ok "7: two take a free lease at once: the second push fails whole" || fail "7: both took it: $(tags '')"

# --- 8. a shard takes its group back; the lander's push and the take-back cannot both win
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7
newshard "$id7"; look 1 ""; look 1 ""
[[ ${#handed[@]} -eq 1 && ${handed_ns[*]} == 7 && ${#group[@]} -eq 0 && $(tags 'q/*') == "q/$id7 " ]] && ok "8: queued, a lease listed: the shard waits, its member is not checked again" || fail "8: waiting: ${handed[*]} / ${handed_ns[*]}"
SKEW=3000 look 1 now
[[ ${#handed[@]} -eq 0 && ${group[*]} == 7 && -z $(tags 'q/*') && ! -e $fx/calls ]] && ok "8: the lander is lost (its lease over): the group is taken back and lands here as before" || fail "8: lost lander: group=${group[*]} tags=$(tags 'q/*')"
m=$(om); lc; [[ $(om) == "$m" ]] && ok "8: a group taken back is not landed by the lander" || fail "8: landed after the take-back"
id8=$(ID 2 1); hand 2 "$id8" 8; newshard "$id8"
# (the shard takes it back right before the lander's push, after every check of the lander passed)
HOOK='( unset BATCH_ONE_LANDER; look 2 "" ); '
m=$(om); lc; unset HOOK
[[ $(om) == "$m" && -z $(tags 'q/*') ]] && ok "8: taken back right before the lander's push: the push is refused whole, main is not moved" || fail "8: race: $(line) $(tags 'q/*')"
# the other way round: the lander's push first, then the shard's take-back: the tag is gone, main is read, found
world; lc; id8=$(ID 2 1); hand 2 "$id8" 8; lc; newshard "$id8"
( unset BATCH_ONE_LANDER; look 2 ""; [[ ${#group[@]} -eq 0 && ${#handed[@]} -eq 0 && $(<"$fx/calls") == "FOUND=8:$(om) --land-group 8" ]] ) && ok "8: landed first: the take-back finds its tag gone, reads main and reports it landed (never planned again)" || fail "8: landed then taken back: $(cat "$fx/calls" 2>/dev/null)"
# its tag gone and main cannot be read: nothing is concluded
world; lc; id8=$(ID 2 1); hand 2 "$id8" 8; lc; newshard "$id8"
( gmr_fetch() { return 1; }; look 2 now; [[ ${#handed[@]} -eq 1 && ${#group[@]} -eq 0 && ! -e $fx/calls ]] ) && ok "8: its tag gone and main unread: neither landed nor back, looked at again" || fail "8: unread main concluded something"

# --- 9. the switch goes off while a group waits
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7; move .github/batch-loop-order "# order"; m=$(om)
lc; [[ $LRC == 2 && $(om) == "$m" && $(tags 'q/*') == "q/$id7 " ]] && ok "9: the switch off on main: the lander stands down, pushes nothing, deletes nothing" || fail "9: lander: $LRC"
ol_lock_drop 2>/dev/null; [[ -z $(tags lock)$(tags 'alive/*') ]] && ok "9: it gives its lease up as it leaves" || fail "9: lease left: $(tags '')"
newshard "$id7"; ( unset BATCH_ONE_LANDER; look 1 ""; [[ ${group[*]} == 7 && ${#handed[@]} -eq 0 ]] ) && [[ -z $(tags 'q/*') ]] && ok "9: the shard, its switch off at its next pass, takes the group back: none is lost" || fail "9: shard"
# the lander's whole life: it takes the lease, lands, and ends with the loop, its lease given up
world; id7=$(ID 1 1)
( n=0; ol_cycle_real=$(declare -f ol_cycle); eval "${ol_cycle_real/ol_cycle/ol_cycle_1}"
  ol_cycle() { n=$(( n + 1 )); (( n != 2 )) || hand 1 "$id7" 7; WS=$LWS; BC=$fx/bc0.lander; (( n <= 3 )) || return 2; ol_cycle_1; }
  WS=$LWS; BC=$fx/bc0.lander; ol_lander $(( $(command date +%s) + 60 )) 0 2>> "$fx/log" )
[[ $(line) == "7 " && -z $(tags '') ]] && ok "9: ol_lander: lease, landing, and nothing left behind at its end" || fail "9: life: $(line) / $(tags '')"

# --- 10. the loop's side: when a group is handed over, and that nothing changes with the switch off
hands() {  # $1 the switch, $2 'last' or '', $3 shards, $4 kept tries, $5 times member 7 came back: the id handed to --land-group ("" none)
  ( BATCH_ONE_LANDER=$1; [[ -n $1 ]] || unset BATCH_ONE_LANDER; shards=$3; shard=4; end=$(( $(command date +%s) + 3600 ))
    newshard; group=(7 8); group_since=1; keep_tries=$4; keep_first=0; ol_seq=0; ol_backs[7]=$5; BC=$fx/bch; rm -f "$BC".ol.hand.*
    land_keep_ok() { return 1; }; handed_look() { :; }
    bash() { echo "${BATCH_LAND_HAND:+hand}"; [[ -z ${BATCH_LAND_HAND:-} ]] || { printf 'b t 1\n7 c h\n' > "$BC.ol.hand.$BATCH_LAND_HAND"; return "${HRC:-12}"; }; }
    o=$(land_group $2 2>/dev/null); ol_looked=5; land_group $2 > /dev/null 2>&1; echo "${o:-none} ${#handed[@]} ${handed_ns[*]:-} ${#group[@]}${HRC:+ $ol_looked}" )
}
[[ $(hands 1 "" 14 0 0) == "hand 1 7 0" ]] && ok "10: on: the group is planned with an id, and on exit 12 kept as handed (its members are not checked again)" || fail "10: on: $(hands 1 "" 14 0 0)"
[[ $(HRC=13 hands 1 "" 14 0 0) == "hand 1 7 0 0" && $(HRC=12 hands 1 "" 14 0 0) == "hand 1 7 0 5" ]] && ok "10: exit 13 (the hand-over's push gave no answer): kept as handed, and its tags and main are read at the very next look" || fail "10: 13: $(HRC=13 hands 1 "" 14 0 0)"
[[ $(hands "" "" 14 0 0) == "none 0  0" && $(hands 0 "" 14 0 0) == "none 0  0" ]] && ok "10: off or unset: no id, landed here as before" || fail "10: off: $(hands "" "" 14 0 0)"
[[ $(hands 1 last 14 0 0) == "none 0  0" && $(hands 1 "" 1 0 0) == "none 0  0" && $(hands 1 "" 14 1 0) == "none 0  0" && $(hands 1 "" 14 0 3) == "none 0  0" ]] &&
  ok "10: never handed over: the job's last landing, one shard alone, a kept try, a member that came back 3 times" || fail "10: exceptions: $(hands 1 last 14 0 0)|$(hands 1 "" 1 0 0)|$(hands 1 "" 14 1 0)|$(hands 1 "" 14 0 3)"
( newshard; BC=$fx/none; WS=$fx/none; git() { echo called >> "$fx/gitcalls"; }; handed_look; handed_look now; [[ ! -e $fx/gitcalls ]] ) && ok "10: nothing handed over: the look does nothing (no read, no push)" || fail "10: the look reads with nothing handed"
# --- 11. --land-group itself: BATCH_LAND_HAND once planned, BATCH_LAND_FOUND from the loop
body=$(sed -n '/^  --land-group)/,/^  --sweep)/p' "$here/tools/batch_pr.sh" | sed '1d;$d' | sed '$ s/ ;;$//')
[[ $body == *'BATCH_LAND_FOUND'*'ol_hand "$tip" "$BATCH_LAND_HAND"'*'hand_unsure ? 13 : 12'* ]] || fail "11: the landing's text was not found"
lg() {  # the landing of #7 and #8 in shard 1, as the loop calls it; #8 cannot be planned. Prints its exit and what it reported
  ( shard 1; rm -rf "$BC".[78] "$fx/calls"; mkdir -p "$BC.7" "$BC.8"; echo 'PLANNED=1' > "$BC.7/land.try.sh"; export "$@"
    bash() {
      if [[ -n ${BATCH_LAND_ONE:-} ]]; then local live par cf; read -r live par cf <<< "$BATCH_LAND_ONE"
        [[ $2 == 7 ]] || { echo nothing; return 0; }
        echo "${P[7]}" >> "$cf"; mkcommit "$par" "${H[7]}" "${P[7]}" "${C[7]}" "[batch] 1 files from @u7 (#7)"; return 0; fi
      echo "resume $(basename "$BC") $(tr '\n' ' ' < "$BC/land.sh")" >> "$fx/calls"
    }
    set -- --land-group 7 8; ( eval "$body" ) > /dev/null 2>> "$fx/log"; echo "rc=$? $(tr '\n' '|' < "$fx/calls" 2>/dev/null)" )
}
world; lc; : > "$fx/log"; r=$(lg BATCH_LAND_HAND=111-1-1-1); [[ -z ${DEBUG11:-} ]] || cat "$fx/log"
[[ $r == "rc=12 resume bc1.8 PUSH_FAILED=1 |" && $(tags 'q/*') == "q/111-1-1-1 " && $(om) == "$M0" ]] && ok "11: planned, handed over: exit 12, nothing pushed to main, its member not reported; the one that left the plan is, as before" || fail "11: hand: $r / $(tags 'q/*')"
read -r b t _ < "$fx/bc1.ol.hand.111-1-1-1"; [[ $b == "$M0" && $t == "$(git -C "$fx/o.git" rev-parse "$OL_NS/q/111-1-1-1")" && $(sed -n 2p "$fx/bc1.ol.hand.111-1-1-1") == "7 $t ${H[7]}" ]] &&
  ok "11: its record: the plan's main, the chain's tip (the tag), each member with its commit and head" || fail "11: record: $(cat "$fx/bc1.ol.hand.111-1-1-1")"
world; r=$(lg BATCH_LAND_HAND=111-1-1-2)
[[ $r == "rc=0 resume bc1.7 PLANNED=1 MERGED=$(om) |resume bc1.8 PUSH_FAILED=1 |" && $(line) == "7 " && -z $(tags 'q/*') && ! -e $fx/bc1.ol.hand.111-1-1-2 ]] && ok "11: no lander's lease listed: landed here in its own push, as before" || fail "11: no lander: $r"
# (the hand-over's push gives no answer: where the group is, is not known)
world; lc; r=$( _sob_push() { SOB_ERR="fatal: the remote end hung up unexpectedly"; return 1; }; lg BATCH_LAND_HAND=111-1-1-3 )
[[ $r == "rc=13 resume bc1.8 PUSH_FAILED=1 |" && -s $fx/bc1.ol.hand.111-1-1-3 && $(om) == "$M0" ]] && ok "11: the hand-over's push gave no answer, its tag not taken back: exit 13, held as handed over, never landed here as well" || fail "11: unsure hand: $r"
# (... it was pushed after all: the tag is there, taken back under its value: landed here)
shard 1; real=$(declare -f _sob_push); k=0
r=$( eval "${real/_sob_push/sob_real}"; _sob_push() { k=$(( k + 1 )); sob_real "$@"; local rc=$?; (( k != 1 )) || { SOB_ERR=lost; return 1; }; return $rc; }
     rc=0; ol_hand "$M0" 222-1-1-1 2>/dev/null || rc=$?; echo "$rc" )
[[ $r == 1 && -z $(tags 'q/*') ]] && ok "11: pushed after all (the answer lost): its tag is taken back under its value, and the group lands here as before" || fail "11: taken back at once: $r $(tags 'q/*')"
# (... pushed, and landed by the lander before it could be taken back: not landed here as well)
r=$( eval "${real/_sob_push/sob_real}"; _sob_push() { k=$(( k + 1 )); (( k != 1 )) || { sob_real "$@"; git -C "$fx/o.git" update-ref -d "$OL_NS/q/222-1-1-2"; SOB_ERR=lost; return 1; }; sob_real "$@"; }
     rc=0; ol_hand "$M0" 222-1-1-2 2>/dev/null || rc=$?; echo "$rc" )
[[ $r == 2 ]] && ok "11: pushed, the answer lost, and its tag gone since (landed or given back): held as handed over, main is read first" || fail "11: gone since: $r"
world; r=$(lg "BATCH_LAND_FOUND=7:$M0")
[[ $r == "rc=0 resume bc1.7 PLANNED=1 MERGED=$M0 |resume bc1.8 PUSH_FAILED=1 |" && $(om) == "$M0" ]] && ok "11: found by the loop: no plan, no push; the found member is reported landed with its plan, the other left open" || fail "11: found: $r"
world; r=$(lg BATCH_X=1)
[[ $r == "rc=0 resume bc1.7 PLANNED=1 MERGED=$(om) |resume bc1.8 PUSH_FAILED=1 |" && $(line) == "7 " && -z $(tags '') ]] && ok "11: neither set (the switch off): a group lands as before, and no tag is written" || fail "11: off: $r / $(tags '')"
# --- 12. the real script, tools/batch_pr.sh --lander, in a clone without the pull requests' files (blob:none), with the
# real merger's turn, push gap, publisher switch and reservation switch (none is on, on this main): nothing is stubbed
world; git -C "$fx/o.git" config uploadpack.allowfilter true; git -C "$fx/o.git" config uploadpack.allowanysha1inwant true
git clone -q --filter=blob:none --no-checkout "file://$fx/o.git" "$fx/wp" 2>/dev/null
blob7=$(git -C "$fx/s" rev-parse "h7:proofs/a.lean")
GIT_NO_LAZY_FETCH=1 git -C "$fx/wp" cat-file -e "$blob7" 2>/dev/null && fail "12: the fixture's clone holds the pull request's file"
wait_for() { local i; for (( i = 0; i < $1; i++ )); do eval "$2" && return 0; command sleep 1; done; return 1; }
command sleep 400 & lp=$!
( WS=$fx/wp BC=$fx/bcp BATCH_LANDER_END=$(( $(command date +%s) + 120 )) BATCH_LANDER_LOOP=$lp BATCH_LANDER_POLL=1 BATCH_PUSH_GAP=150 BATCH_PUSH_STAMP=$fx/stamp \
    command bash "$here/tools/batch_pr.sh" --lander > "$fx/lander.out" 2> "$fx/lander.err" ) & lpid=$!
wait_for 60 '[[ -n $(tags lock) ]]' && ok "12: the script takes the lease" || fail "12: no lease: $(tail -n 3 "$fx/lander.err")"
id=$(ID 1 1); plan 1 "$id" 7 8; t=$TIP; move proofs/other.lean x; shard 1; ol_hand "$t" "$id" 2>/dev/null || fail "12: not handed over"
wait_for 90 '[[ $(line) == "move proofs/other.lean 7 8 " ]]' && [[ -z $(tags 'q/*') && $(git -C "$fx/o.git" show refs/heads/main:proofs/a.lean) == p7 && -s $fx/stamp ]] &&
  ok "12: a group planned on an older main lands: made again on main, pushed with its tag's deletion, the push stamped" || fail "12: $(line) / $(tags '') / $(tail -n 4 "$fx/lander.err" | cut -c1-300)"
GIT_NO_LAZY_FETCH=1 git -C "$fx/wp" cat-file -e "$blob7" 2>/dev/null && fail "12: the lander fetched the pull request's file" || ok "12: without ever holding the pull requests' files (a partial clone pushes the chain)"
newshard "$id"; look 1 now; [[ $(<"$fx/calls") == "FOUND=7:$(git -C "$fx/o.git" rev-parse refs/heads/main^1) 8:$(om) --land-group 7 8" ]] && ok "12: its shard finds both members on main" || fail "12: found: $(cat "$fx/calls" 2>/dev/null)"
kill "$lp" 2>/dev/null; wait "$lp" 2>/dev/null; wait "$lpid"; rc=$?
[[ $rc -eq 0 && -z $(tags '') ]] && ok "12: its loop gone, the script ends and gives its lease up" || fail "12: end: rc=$rc $(tags '')"
! grep -qE 'unbound variable|syntax error|command not found|No such file' "$fx/lander.err" && ok "12: nothing unset, nothing missing in the script's own run" || fail "12: $(grep -E 'unbound variable|syntax error|command not found|No such file' "$fx/lander.err" | head -3)"
# (GitHub takes no atomic push: the script says so once and ends with 3; the loop begins no lander again in that job)
world; command sleep 400 & lp=$!; printf '#!/bin/sh\nfor a in "$@"; do [ "$a" = --atomic ] && [ -e "%s" ] && { echo "fatal: the receiving end does not support --atomic push" >&2; exit 128; }; done\nexec "%s" "$@"\n' "$fx/no-atomic" "$(command -v git)" > "$fx/bin/git"; chmod +x "$fx/bin/git"
( WS=$fx/w3 BC=$fx/bcq BATCH_LANDER_END=$(( $(command date +%s) + 120 )) BATCH_LANDER_LOOP=$lp BATCH_LANDER_POLL=1 command bash "$here/tools/batch_pr.sh" --lander > "$fx/lander.out" 2> "$fx/lander.err" ) & lpid=$!
wait_for 60 '[[ -n $(tags lock) ]]' || fail "12: no lease"
id=$(ID 1 1); : > "$fx/no-atomic"; hand 1 "$id" 7 || fail "12: not handed"; wait "$lpid"; rc=$?; kill "$lp" 2>/dev/null; rm -f "$fx/bin/git" "$fx/no-atomic"
[[ $rc -eq 3 && $(om) == "$M0" && $(tags 'q/*') == "q/$id " ]] && grep -q '^::error title=One lander::' "$fx/lander.out" && ok "12: GitHub takes no atomic push: an error is shown, the script ends with 3, main and the group untouched" || fail "12: no atomic: rc=$rc $(tags '') $(tail -n 2 "$fx/lander.err")"
grep -q '(( ol_rc != 3 )) || ol_never=1' "$here/tools/batch_pr.sh" && grep -q 'if \[\[ -z ${ol_never:-} \]\]; then' "$here/tools/batch_pr.sh" && ok "12: the loop begins no lander again after that end" || fail "12: never-again wiring"
# ======== 2 Jan, after an independent review (R1 to R5, S1, S2): each of these fails on the first version ========
# --- R1. the tags are asked for by name: GitHub sends the lander's tags, never the repository's every ref (one per
# pull request: ~20 MB a listing, the read GitHub limits first)
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7 || fail "R1: not handed"; shard 1; rm -f "$fx/trace"
GIT_TRACE_PACKET="$fx/trace" ol_ls || fail "R1: the tags were not read"
grep -q 'ref-prefix refs/tags/oma-land/' "$fx/trace" && ! grep -qE '[<>] [0-9a-f]{40} refs/(pull|heads)/' "$fx/trace" &&
  ok "R1: the tags' read asks for refs/tags/oma-land/ alone: no pull request's ref is sent" || fail "R1: $(grep -cE '[<>] [0-9a-f]{40} refs/(pull|heads)/' "$fx/trace") other refs were listed"
[[ $(awk '{ print $2 }' "$BC.ol.ls" | sort | tr '\n' ' ') == "$OL_NS/alive/$OL_END $OL_NS/lock $OL_NS/q/$id7 " && $(awk -v r="$OL_NS/q/$id7" '$2 == r { print $1 }' "$BC.ol.ls") == "$TIP" ]] &&
  ok "R1: and what it reads is whole: the lease, its end, the queued group at its tip" || fail "R1: read: $(cat "$BC.ol.ls")"
x=$(declare -f ol_ls ol_hand ol_cycle ol_lock_take ol_back handed_look; sed -n '/^  --lander)/,/^  --land-group)/p' "$here/tools/batch_pr.sh")
[[ $x == *ol_ls*handed_look* && $x != *ls-remote* ]] &&
  ok "R1: nothing of the lander, on either side, lists the repository's refs (no ls-remote)" || fail "R1: a listing of every ref is left"
# --- R2. the land audit's stop (.github/land-audit-stop) on main: nothing lands from the lander, whatever waits
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7 || fail "R2: not handed"
move .github/land-audit-stop "stop 1 x y site"; m=$(om); lc
[[ $LRC == 2 && $(om) == "$m" && $(tags 'q/*') == "q/$id7 " ]] && grep -q "the land audit's stop is on main" "$fx/log" && ok "R2: a group handed over before the stop came: not landed; the lander ends" || fail "R2: landed under the stop: $LRC $(line)"
ol_lock_drop 2>/dev/null; newshard "$id7"; look 1 ""
[[ ${group[*]} == 7 && -z $(tags '') ]] && ok "R2: its lease given up, the shard takes the group back: planned again there, where the stop is read" || fail "R2: shard: ${group[*]} / $(tags '')"
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7; m=$(om)
r=$( git() { [[ " $* " == *" ls-tree "*"land-audit-stop"* ]] && return 1; command git "$@"; }; lc; echo "$LRC" )
[[ $r == 1 && $(om) == "$m" && $(tags 'q/*') == "q/$id7 " ]] && ok "R2: main's tree cannot be read: nothing is pushed at that look" || fail "R2: unread tree: $r $(line)"
# (today's landing too: a plan made before the stop came is not made again on a main that holds it, but planned again)
world; plan 1 x 7; members=("7:$TIP"); chainf=$fx/cf; echo proofs/a.lean > "$chainf"; b=$(git -C "$WS" rev-parse refs/batch/main)
move proofs/other.lean x; git -C "$WS" fetch -q origin '+refs/heads/main:refs/batch/main' 2>/dev/null
group_rebase "$b" "$(git -C "$WS" rev-parse refs/batch/main)" 2>/dev/null && ok "R2: group_rebase: main moved, nothing the plan read: made again (as before)" || fail "R2: group_rebase refuses an unrelated move"
members=("7:$TIP"); move .github/land-audit-stop "stop 1 x y site"; git -C "$WS" fetch -q origin '+refs/heads/main:refs/batch/main' 2>/dev/null
! group_rebase "$b" "$(git -C "$WS" rev-parse refs/batch/main)" 2>/dev/null && ok "R2: group_rebase: the stop came since the plan: planned again (where plan_landing reads it)" || fail "R2: group_rebase made the chain again on a main that holds the stop"
# --- R3. only what a batch may land: new files under proofs/, reductions/ or statements/, or a changed proof, as many
# as the subject says
world; lc; shard 3; m=$(om)
x=$(mkcommit "$M0" "${H[11]}" tools/lint.py x "[batch] 1 files from @u11 (#11)"); _sob_push "$x:$OL_NS/q/$(ID 3 1)" 2>/dev/null
lc; [[ $(om) == "$m" && -z $(tags 'q/*') ]] && ok "R3: a chain that lands tools/lint.py from an open pull request: never landed" || fail "R3: landed a file outside the submissions: $(line)"
world; lc; shard 3; m=$(om)
x=$(mkcommit "$M0" "${H[7]}" proofs/a.lean p7 "[batch] 5 files from @u7 (#7)"); _sob_push "$x:$OL_NS/q/$(ID 3 2)" 2>/dev/null
lc; [[ $(om) == "$m" && -z $(tags 'q/*') ]] && ok "R3: a subject that says 5 files on a commit of 1: never landed" || fail "R3: landed a false count: $(line)"
world; lc; shard 3; m=$(om)
x=$(mkcommit "$M0" "${H[13]}" statements/a.lean s2 "[batch] 1 files from @u13 (#13)"); _sob_push "$x:$OL_NS/q/$(ID 3 3)" 2>/dev/null
lc; [[ $(om) == "$m" && -z $(tags 'q/*') ]] && ok "R3: a chain that changes a statement on main: never landed" || fail "R3: landed a changed statement: $(line)"
id12=$(ID 1 4); hand 1 "$id12" 12 && lc; [[ $(line) == "12 " && $(git -C "$fx/o.git" show refs/heads/main:proofs/old.lean) == o2 ]] && ok "R3: a changed proof, which a batch may land, still lands" || fail "R3: a changed proof: $(line) $(tail -n 2 "$fx/log")"
# --- R4. refused pushes: a longer wait each time, and an end
refuser() {  # git, for the lander: a push that names $1 is refused with the text in $fx/refuse, while that file is there
  printf '#!/bin/sh\nif [ -e "%s" ]; then p=0; m=0; for a in "$@"; do [ "$a" = push ] && p=1; case "$a" in *%s*) m=1;; esac; done\n  [ $p$m = 11 ] && { echo x >> "%s"; cat "%s" >&2; exit 1; }; fi\nexec "%s" "$@"\n' \
    "$fx/refuse" "$1" "$fx/pushes" "$fx/refuse" "$(command -v git)" > "$fx/bin/git"; chmod +x "$fx/bin/git"; rm -f "$fx/pushes" "$fx/sleeps"
}
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7; m=$(om); refuser refs/heads/main
echo " ! [remote rejected] main (atomic transaction failed)" > "$fx/refuse"; sleep() { echo "$1" >> "$fx/sleeps"; }
for (( i = 0; i < 25; i++ )); do lc; (( LRC == 3 )) || break; done; sleep() { :; }
[[ $LRC == 4 && $(wc -l < "$fx/pushes") -eq 10 && $(om) == "$m" && $(tags 'q/*') == "q/$id7 " ]] && grep -q '^::error title=One lander::' "$fx/lout" &&
  ok "R4: main refused 10 times in a row: the lander stands down for the job, with an error shown; main and the group untouched" || fail "R4: $LRC after $(wc -l < "$fx/pushes" 2>/dev/null) refused pushes"
[[ $(head -1 "$fx/sleeps") -le 4 && $(sort -n "$fx/sleeps" | tail -1) -ge 120 && $(awk '{ t += $1 } END { print (t >= 400) }' "$fx/sleeps") == 1 ]] && ok "R4: and it waited longer each time (2 s at first, 120 s at the end: over 6 minutes in all)" || fail "R4: waits: $(tr '\n' ' ' < "$fx/sleeps")"
rm -f "$fx/refuse"; OL_REFUSED=0; lc; [[ $LRC == 0 && $(line) == "7 " && $OL_REFUSED == 0 ]] && ok "R4: a push that lands clears the count" || fail "R4: after the refusals: $LRC"
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7; m=$(om); refuser refs/heads/main
echo "remote: error: GH013: Repository rule violations found for refs/heads/main" > "$fx/refuse"
for (( i = 0; i < 25; i++ )); do lc; (( LRC == 3 )) || break; done
[[ $LRC == 4 && $(wc -l < "$fx/pushes") -eq 1 && $(om) == "$m" ]] && ok "R4: refused by a rule: it stands down at once, after one push" || fail "R4: rule: $LRC after $(wc -l < "$fx/pushes" 2>/dev/null) pushes"
world; refuser oma-land/lock; echo " ! [remote rejected] lock (hook error)" > "$fx/refuse"
for (( i = 0; i < 25; i++ )); do lc; (( LRC == 1 )) || break; done
[[ $LRC == 4 && $(wc -l < "$fx/pushes") -eq 10 && -z $(tags '') ]] && ok "R4: the lease itself refused 10 times: it stands down (and nobody hands over: no lease is listed)" || fail "R4: lease: $LRC after $(wc -l < "$fx/pushes" 2>/dev/null) pushes"
rm -f "$fx/bin/git" "$fx/refuse"
# --- R5. 16 batches at most in a hand-over or a landing (the most the lander takes in one chain)
chunks() {  # $1 the switch, $2 'last' or '': the sizes of the landings of a group of 17, and what stays in the group
  ( BATCH_ONE_LANDER=$1; [[ -n $1 ]] || unset BATCH_ONE_LANDER; shards=14; shard=4; end=$(( $(command date +%s) + 3600 ))
    newshard; group=($(seq 101 117)); group_since=1; keep_tries=0; keep_first=0; ol_seq=0; BC=$fx/bch; rm -f "$BC".ol.hand.*
    land_keep_ok() { return 1; }; handed_look() { :; }
    bash() { echo "$(( $# - 2 ))" >> "$fx/sizes"; [[ -z ${BATCH_LAND_HAND:-} ]] || { shift 2; printf 'b t 1\n'"$(printf '%s c h\\n' "$@")" > "$BC.ol.hand.$BATCH_LAND_HAND"; return 12; }; }
    rm -f "$fx/sizes"; land_group $2 2>/dev/null; echo "$(tr '\n' ' ' < "$fx/sizes")/ ${group[*]:-} / ${#handed_ns[@]}" )
}
[[ $(chunks 1 "") == "16 / 117 / 16" ]] && ok "R5: a group of 17 (groups that came back together): 16 are handed over, the last stays for the next landing" || fail "R5: $(chunks 1 "")"
[[ $(chunks 1 last) == "16 1 /  / 0" ]] && ok "R5: at the job's last landing: 16 land, then the rest, none left" || fail "R5: last: $(chunks 1 last)"
[[ $(chunks "" "") == "17 /  / 0" && $(chunks 0 last) == "17 /  / 0" ]] && ok "R5: the switch off: one landing of 17, as before" || fail "R5: off: $(chunks "" "")"
# --- S1. oldest filing first, file by file, whatever the groups' order
world; lc; idA=$(ID 1 1); hand 1 "$idA" 5 9 || fail "S1: not handed"; idB=$(ID 2 1); hand 2 "$idB" 7 || fail "S1: not handed"; lc
[[ $(line) == "7 " && $(tags 'q/*') == "q/$idA " ]] && ok "S1: groups {5, 9} and {7}, #9 and #7 file the same proof: #7 lands, the other group stays out of that push" || fail "S1: $(line) / $(tags 'q/*')"
lc; [[ $(line) == "7 " && -z $(tags 'q/*') ]] && ok "S1: then its plan is void (main holds the file): back to its shard, where #5 is planned again and #9's file turned away" || fail "S1: after: $(line) / $(tags 'q/*')"
# --- S2. the report of a group found on main ends its waits with the job, as a landing does
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7; lc; newshard "$id7"
( end=1000000; bash() { echo "${BATCH_LAND_DEADLINE:-unset}" > "$fx/dl"; }; look 1 now ); [[ $(cat "$fx/dl" 2>/dev/null) == $(( 1000000 + 4200 - 3000 )) ]] && ok "S2: it is given the loop's deadline (BATCH_LAND_DEADLINE)" || fail "S2: deadline: $(cat "$fx/dl" 2>/dev/null)"
# ======== 2 Jan, after the second reading (A, B, the file's mode): A and the mode fail on the second version ========
# --- A. two groups that each hold an older file of the other ({5, 9} and {7, 10}: #7 and #9 file one proof, #5 and #10
# another): none waits for the other; the group with the oldest filing lands, the other goes back
world; lc; idA=$(ID 1 1); hand 1 "$idA" 5 9 || fail "A: not handed"; idB=$(ID 2 1); hand 2 "$idB" 7 10 || fail "A: not handed"; lc
[[ $LRC == 0 && $(line) == "5 9 " && $(tags 'q/*') == "q/$idB " ]] && ok "A: each holds an older file of the other: the group with the oldest filing lands at the first look" || fail "A: $LRC line=$(line) / $(tags 'q/*')"
lc; [[ $(line) == "5 9 " && -z $(tags 'q/*') ]] && ok "A: and the other is void (main holds its files): back to its shard at the next look, not after 90 minutes" || fail "A: after: $(line) / $(tags 'q/*')"
# --- the file's mode: a proof as an executable file or as a symbolic link is never landed (every landing writes 100644)
world; lc; shard 3; m=$(om)
x=$(mkcommit "$M0" "${H[14]}" proofs/x.lean p14 "[batch] 1 files from @u14 (#14)" 100755); _sob_push "$x:$OL_NS/q/$(ID 3 1)" 2>/dev/null
y=$(mkcommit "$M0" "${H[15]}" proofs/l.lean p15 "[batch] 1 files from @u15 (#15)" 120000); _sob_push "$y:$OL_NS/q/$(ID 3 2)" 2>/dev/null
[[ $(git -C "$WS" rev-parse "$x:proofs/x.lean") == "$(git -C "$fx/o.git" rev-parse "${H[14]}:proofs/x.lean")" && $(git -C "$WS" ls-tree "$y" proofs/l.lean | cut -c1-6) == 120000 ]] || fail "mode: the fixture's chains are not the heads' files"
lc; [[ $(om) == "$m" && -z $(tags 'q/*') ]] && ok "mode: a chain that lands an executable file, and one that lands a symbolic link (each the very file of its head): never landed" || fail "mode: landed: $(line) / $(tags 'q/*')"
# --- B. a head that cannot be read stops the push, and says so; the lander's caps can be set on main
world; lc; id7=$(ID 1 1); hand 1 "$id7" 7; rm -f "$PRDIR/7.json"; m=$(om); lc
[[ $LRC == 1 && $(om) == "$m" && $(tags 'q/*') == "q/$id7 " ]] && grep -q 'a head of the 1 batches could not be read: nothing is pushed at this look' "$fx/log" && ok "B: a head that cannot be read: nothing pushed at that look, and the log says why" || fail "B: unread head: $LRC $(tail -n 1 "$fx/log")"
world; move .github/batch-loop-order $'BATCH_ONE_LANDER 1\nBATCH_LANDER_GROUPS 1   # one group a push'; lc
id7=$(ID 1 1); hand 1 "$id7" 7; id8=$(ID 2 1); hand 2 "$id8" 8; lc
[[ $(line) == "move .github/batch-loop-order 7 " && $(tags 'q/*') == "q/$id8 " ]] && ok "B: BATCH_LANDER_GROUPS 1 in .github/batch-loop-order on main: one group a push, from the lander's next look" || fail "B: cap: $(line) / $(tags 'q/*')"
grep -q 'BATCH_LAND_TRY_MINUTES BATCH_ONE_LANDER \\$' "$here/tools/batch_pr.sh" && grep -q '^             BATCH_LANDER_BATCHES BATCH_LANDER_GROUPS; do lo_job\[\$x\]=' "$here/tools/batch_pr.sh" && ok "B: the loop takes both names in .github/batch-loop-order" || fail "B: names"
# --- wiring
grep -q ' BATCH_ONE_LANDER ' <<< "$(sed -n '/^    for x in BATCH_READY_FIRST/,/do lo_job/p' "$here/tools/batch_pr.sh")" && ok "the switch can be set in .github/batch-loop-order only (read at every pass)" || fail "order name"
grep -q '^        in_group "$n" "${handed_ns\[@\]}" && continue' "$here/tools/batch_pr.sh" && grep -q '^        handed_look   #' "$here/tools/batch_pr.sh" && grep -q '^      handed_look ${1:+now}$' "$here/tools/batch_pr.sh" &&
  ok "the loop looks at its handed groups between batches and at every landing (now, at the job's last)" || fail "loop wiring"
grep -q 'if (( shard == 0 && shards > 1 )) && \[\[ ${BATCH_ONE_LANDER:-0} == 1 \]\] && ! {' "$here/tools/batch_pr.sh" && grep -q '^  --lander)' "$here/tools/batch_pr.sh" && ok "only shard 0 begins a lander, and only with the switch on" || fail "lander wiring"
n=$(grep -c 'refs/heads/main' <<< "$(declare -f ol_cycle)"); [[ $n -eq 2 && $(declare -f ol_cycle) == *'opts=(--atomic)'* ]] && ok "the lander moves main in one place only, in an atomic push" || fail "main is written in $n places"
(( FAILS == 0 )) && echo "batch one lander: all checks passed"
exit $(( FAILS > 0 ))
