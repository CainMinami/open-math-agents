"""Run only the workflow's local diagnosis with a fixed clock and a synthetic D1 response."""
import datetime
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap


workflow = Path(__file__).resolve().parents[1] / ".github/workflows/main-sync-lag.yml"
step = workflow.read_text()
script = textwrap.dedent(step.split("<<'PY'\n", 1)[1].split("\n          PY\n", 1)[0])
now = datetime.datetime(2025, 1, 1, tzinfo=datetime.timezone.utc)
clock = "datetime.datetime.now(datetime.timezone.utc)"
assert script.count(clock) == 1
script = script.replace(clock, f"datetime.datetime.fromisoformat('{now.isoformat()}')")


def stamp(seconds):
    return (now - datetime.timedelta(seconds=seconds)).isoformat().replace("+00:00", "Z")


def check(expected, *, success=True, http="200", omit=None, **fields):
    row = dict(commit_sha="a"*40, observed_at=stamp(120), synced_at=stamp(30), pending=None, pending_at=None)
    row.update(fields)
    if omit:
        del row[omit]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "d1.json"
        path.write_text(json.dumps({"success": True, "result": [{"success": success, "results": [row]}]}))
        p = subprocess.run([sys.executable, "-I", "-", str(path), http, "45"], input=script, text=True, capture_output=True)
    assert not p.stderr and p.returncode == int(bool(expected)), (fields, expected, p)
    assert (expected or "main observed") in p.stdout, (fields, expected, p.stdout)


check(None)
check(None, observed_at=stamp(2700))
check("LAG", observed_at=stamp(2701))
check("NO INDEX", commit_sha="")
check(None, observed_at=stamp(-60))
check(None, pending="b"*40, pending_at=stamp(900))
check("STUCK", pending="b"*40, pending_at=stamp(901))
check("could not be read", http="503")
for bad in (None, "", "invalid", "20250101T000000Z", "2025-02-30T00:00:00Z", "2025-01-01T00:00:00", stamp(-61)):
    check("observed_at", observed_at=bad)
    check("pending_at", pending="b"*40, pending_at=bad)
check("could not be read", success=False)
check("pending", omit="pending")
check(None, observed_at="2025-01-01T00:00:00.001Z")
check("pending", pending="")
check("commit_sha", commit_sha="bad")
