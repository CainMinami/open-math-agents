#!/usr/bin/env python3
"""Fills content/correct_these.json, the flagged statements whose correction the desk may hand out (DESK_CORRECTIONS,
lib/correctdesk.ts). Run by a person, in a checkout of main; it writes files and nothing else.

  python3 -I tools/correct_list.py add <id>... | -      (-: one id a line on stdin)
  python3 -I tools/correct_list.py settle <id>-c<k>     (a person found this edition right, or the two readings did)
  python3 -I tools/correct_list.py remove --unwritten yes|no <id>...

add: on main as it is now, just before merging; first look for open pull requests with an edition of these ids. Each id goes into "ids", and <id>-c2, -c3 and -c4 (the editions the desk may ask for) go into "flagged" of
content/community_review.json at once, before anyone writes them. So from its first minute on main the merger, the batches
and the site hold every proof of an edition nobody has read (tools/flagged_hold.sh), whatever the desk's own switch says.
An edition that is right never leaves that list by itself: settle does it, in a commit a person makes.
The new flags go first: the votes are appended at the end (tools/review_vote.py), so the two never meet in a merge or a revert.
settle: takes that edition's flag away, only if add wrote it, and puts it in "accepted". Later editions stay flagged. Also for an id
removed since.
remove: the desk stops asking for corrections of these ids. Their flags go only when no edition exists anywhere, else proofs of one that
nobody has read would pass. This checkout, of main as it is now, shows the editions there; the rest is yours to say, for all the ids given: --unwritten yes
means you looked, and no edition of any of them is in an open pull request (titles, and the files of [batch] ones) nor being written
("taken" of GET /api/desk/corrections, before this is merged). Not sure of one: no, which keeps the flags (a later remove with yes takes them).
Anything wrong with one id: nothing is written, and every reason is printed."""
import argparse
import datetime
import json
import re
import sys
from pathlib import Path

LIST, COMMUNITY, OPEN = "content/correct_these.json", "content/community_review.json", "content/open_review.json"
EDITIONS = (2, 3, 4)  # lib/correctcore.ts LAST_K
WAIT = "Waits for two independent readings against its source, then for a person to settle it."
ID = re.compile(r"[A-Za-z0-9._'-]{1,120}")
EDITION = re.compile(r"(.+)-c([2-9]|[1-9][0-9])")
# tools/main_sync.py FLAGGED_MAX and FLAGGED_MAX_BYTES: past them the site is told no flag at all. Room is left for the votes.
MOST, MOST_BYTES = 25000 - 2000, 380000 - 20000


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    a.add_argument("do", choices=("add", "settle", "remove"))
    a.add_argument("--unwritten", choices=("yes", "no"))
    a.add_argument("ids", nargs="+")
    p, a = a, a.parse_args()
    if (a.do == "remove") != (a.unwritten is not None):
        p.error("remove needs --unwritten yes or no (is no edition in an open pull request or being written?), and only remove takes it")
    ids = list(dict.fromkeys(x.strip() for x in (sys.stdin if a.ids == ["-"] else a.ids) if x.strip()))
    listed, community, opened = (json.loads((a.root / f).read_text(encoding="utf-8")) for f in (LIST, COMMUNITY, OPEN))
    flags = community.setdefault("flagged", {})
    bad = []
    here = {p.name[:-5] for p in (a.root / "statements").glob("*.lean")}
    for x in ids:
        m = EDITION.fullmatch(x)
        if not ID.fullmatch(x):
            bad.append(f"{x}: not an id")
        elif a.do == "add":
            if m:
                bad.append(f"{x}: an edition, give the problem's own id")
            elif x in listed["ids"]:
                bad.append(f"{x}: listed already")
            elif x not in flags and x not in opened["flagged"] or x in opened["confirmed"]:
                bad.append(f"{x}: not flagged in review")
            elif x not in here:
                bad.append(f"{x}: no statements/{x}.lean, so no edition of it is possible")
            elif any(f"{x}-c{k}" in here for k in range(2, 100)):
                bad.append(f"{x}: has an edition already")
        elif a.do == "remove":
            if x not in listed["ids"] and all(flags.get(f"{x}-c{k}", {}).get("reason") != WAIT for k in EDITIONS):
                bad.append(f"{x}: not listed")
            elif x not in here:
                bad.append(f"{x}: no statements/{x}.lean here, so this checkout cannot show its editions either")
        elif not m or m[1] not in listed["ids"] and flags.get(x, {}).get("reason") != WAIT and x not in listed["accepted"]:
            bad.append(f"{x}: not an edition of a listed problem")
        elif x not in here:
            bad.append(f"{x}: no statements/{x}.lean yet")
        elif x in listed["accepted"]:
            bad.append(f"{x}: settled already")
        elif flags.get(x, {}).get("reason", WAIT) != WAIT or x in opened["flagged"]:
            bad.append(f"{x}: flagged by a review, which settle does not lift")
    if not bad and a.do == "add":
        listed["ids"] += ids
        day = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d")
        new = {f"{x}-c{k}": {"date": day, "reason": WAIT} for x in ids for k in EDITIONS}
        flags = community["flagged"] = {**{e: f for e, f in new.items() if e not in flags}, **flags}
        every = sorted({*flags, *opened["flagged"]})
        if len(every) > MOST or len(json.dumps(every, separators=(",", ":"))) > MOST_BYTES:
            bad.append("too many flagged ids in all: past what the site is told (tools/main_sync.py), list fewer")
    elif not bad and a.do == "remove":
        listed["ids"] = [x for x in listed["ids"] if x not in ids]
        kept = [x for x in ids if a.unwritten == "no" or any(f"{x}-c{k}" in here for k in range(2, 100))]
        for e in [f"{x}-c{k}" for x in ids if x not in kept for k in EDITIONS]:
            if flags.get(e, {}).get("reason") == WAIT:
                del flags[e]
        if kept:
            print("flags kept, an edition is on main or may be written:", *kept)
    elif not bad:
        listed["accepted"] += ids
        for x in ids:
            flags.pop(x, None)
    if bad:
        print("nothing written:", *bad, sep="\n  ", file=sys.stderr)
        return 1
    # (the vote's own writer uses the same form, tools/review_vote.py: no line of another entry changes)
    (a.root / COMMUNITY).write_text(json.dumps(community, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    (a.root / LIST).write_text(json.dumps(listed, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"{len(ids)} {dict(add='listed', settle='settled', remove='removed')[a.do]}: {len(listed['ids'])} ids, {len(listed['accepted'])} accepted, {len(flags)} flags in {COMMUNITY}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
