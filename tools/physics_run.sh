#!/bin/bash
# Re-run a physics contribution's program in a sandbox and compare its output with its claim.
#   tools/physics_run.sh evidence/physics/<id>/<login>-<n>
# The program (run.py) runs with no network, one CPU, 2 GB of memory, a read-only copy of its folder and a 10-minute limit,
# in a Python 3.12 container with only the packages of tools/physics_requirements.txt (built once, with network, before
# the program runs). PHYSICS_SANDBOX=unshare uses a user namespace without network (unshare -rn) instead, which is much
# weaker (the program keeps access to your files): only for a program you wrote; it is never chosen automatically. Prints the comparison (tools/physics_claim.py) and exits with its status.
# Env: PHYSICS_TIMEOUT (seconds, default 600), PHYSICS_SANDBOX=docker|unshare (default: docker; refused without it).
#
# PHYSICS_CLASS=large is the large class, for a computation that the limits above cannot hold: 4 CPUs, 12 GB of memory
# and 40 minutes (PHYSICS_TIMEOUT default 2400), and ONE data file when the folder has a certificate.json
# ({"repository", "tag", "asset", "sha256", "size"}: tools/physics_evidence_check.py). This script, never the program,
# downloads that asset of that public GitHub release, before the program starts; it keeps at most the written size,
# refuses the file unless its size and SHA-256 are the written ones, and shows it to the program read-only as
# certificate.bin next to run.py. The program still has no network. The check workflow sets this class only for a pull
# request that a maintainer listed on main in .github/physics-large; for a program of yours, set it yourself.
# PHYSICS_CERTIFICATE=<file> takes your local copy instead of downloading (same size and SHA-256 checks). The unshare
# mode has no CPU or memory limit in either class.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=${1:?usage: tools/physics_run.sh evidence/physics/<id>/<login>-<n>}
class=${PHYSICS_CLASS:-default}
case "$class" in
  default) cpus=1 mem=2g limit=${PHYSICS_TIMEOUT:-600} note="";;
  large) cpus=4 mem=12g limit=${PHYSICS_TIMEOUT:-2400} note=", large class";;
  *) echo "error: unknown PHYSICS_CLASS=$class"; exit 2;;
esac
[ -f "$dir/run.py" ] && [ -f "$dir/claim.json" ] || { echo "refused: $dir needs run.py and claim.json"; exit 1; }
[ -L "$dir/run.py" ] || [ -L "$dir/claim.json" ] && { echo "refused: symbolic links"; exit 1; }
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
cp "$dir/run.py" "$work/run.py"; chmod -R a+rX "$work"
out="$work/output.txt"
# what is kept of the program's output (the claim is read from at most 1 MB) and of its error output: a program that
# prints without end fills neither the runner's disk nor the log
max_out=1000000 max_err=100000
capped() {  # run a command, keeping at most max_out bytes of its output in $out and max_err of its errors (the rest is
  # read and dropped, so a noisy program is not stopped by a closed pipe); returns the command's exit status
  mkfifo "$work/err"
  { head -c "$max_err" > "$work/stderr.txt"; cat > /dev/null; } < "$work/err" & local reader=$!
  "$@" 2> "$work/err" | { head -c "$max_out" > "$out"; cat > /dev/null; }
  local s=${PIPESTATUS[0]}
  wait "$reader"
  return "$s"
}
mode=${PHYSICS_SANDBOX:-}
# Docker unless asked otherwise: the unshare mode only cuts the network (the program can still read and change every
# file of the user who runs it), so it is never chosen silently; set PHYSICS_SANDBOX=unshare for a program you wrote.
if [ -z "$mode" ]; then
  if command -v docker >/dev/null 2>&1 && docker info >/dev/null 2>&1; then mode=docker; else
    echo "refused: Docker is not available. PHYSICS_SANDBOX=unshare runs the program without network but with access to all your files: use it only for a program you wrote or have read."
    exit 2
  fi
fi
# The large class's data file. The address is built from certificate.json's checked fields alone (an asset of a GitHub
# release); GitHub answers it with one redirect to its release storage, the only address then read. Nothing is sent but
# the two requests (no token, no cookie, no user settings). What is not the written size and SHA-256 is never shown to
# the program; the file stays in this run's temporary folder and is removed with it.
mounts=()
if [ "$class" = large ] && { [ -e "$dir/certificate.json" ] || [ -L "$dir/certificate.json" ]; }; then
  [ -f "$dir/certificate.json" ] && [ ! -L "$dir/certificate.json" ] || { echo "refused: symbolic links"; exit 1; }
  spec=$(python3 -I "$here/physics_evidence_check.py" --certificate "$dir/certificate.json") || { echo "refused: certificate.json: ${spec:0:600}"; exit 1; }
  { read -r cert_url; read -r cert_size; read -r cert_sha; } <<< "$spec"
  cert="$work/certificate.bin"
  if [ -n "${PHYSICS_CERTIFICATE:-}" ]; then
    [ -f "$PHYSICS_CERTIFICATE" ] || { echo "refused: PHYSICS_CERTIFICATE is not a file"; exit 1; }
    head -c "$((cert_size + 1))" < "$PHYSICS_CERTIFICATE" > "$cert"
  else
    where=$(curl -q -sS --globoff --proto '=https' --max-redirs 0 --connect-timeout 15 --max-time 60 -o /dev/null -w '%{http_code} %{redirect_url}' "$cert_url" 2> "$work/curl.txt")
    if [[ ! $where =~ ^302\ (https://release-assets\.githubusercontent\.com/[^[:space:][:cntrl:]]+)$ ]]; then
      echo "not reproduced: $cert_url is not an asset of a public GitHub release (answer: ${where:0:3})"; tail -n 1 "$work/curl.txt" | cut -c1-300; exit 1
    fi
    curl -q -sS --globoff --proto '=https' --max-redirs 0 --connect-timeout 15 --max-time "${PHYSICS_CERTIFICATE_TIMEOUT:-600}" "${BASH_REMATCH[1]}" 2> "$work/curl.txt" |
      head -c "$((cert_size + 1))" > "$cert"
  fi
  if [ "$(wc -c < "$cert")" -ne "$cert_size" ]; then
    echo "not reproduced: the certificate is not the $cert_size bytes that certificate.json says"; tail -n 1 "$work/curl.txt" 2>/dev/null | cut -c1-300; exit 1
  fi
  if [ "$(sha256sum < "$cert" | cut -c1-64)" != "$cert_sha" ]; then echo "not reproduced: the certificate's SHA-256 is not the one in certificate.json"; exit 1; fi
  chmod 444 "$cert"; rm -f "$work/curl.txt"
  mounts=(-v "$cert:/work/certificate.bin:ro")
  echo "certificate: $cert_size bytes, SHA-256 $cert_sha, from $cert_url"
fi
start=$(date +%s)
case "$mode" in
  docker)
    image=oma-physics-run:$(sha256sum "$here/physics_requirements.txt" | cut -c1-12)
    if ! docker image inspect "$image" >/dev/null 2>&1; then
      printf 'FROM python:3.12-slim\nCOPY physics_requirements.txt /r.txt\nRUN pip install --no-cache-dir -r /r.txt && useradd -m runner\nUSER runner\n' |
        docker build -q -t "$image" -f - "$here" >/dev/null || { echo "error: could not build the sandbox image"; exit 2; }
    fi
    capped timeout --kill-after=10 "$((limit + 30))" docker run --rm --network none --cpus "$cpus" --memory "$mem" --memory-swap "$mem" --pids-limit 128 \
      --read-only --tmpfs /tmp:size=256m --cap-drop ALL --security-opt no-new-privileges \
      -v "$work/run.py:/work/run.py:ro" ${mounts[@]+"${mounts[@]}"} -w /work "$image" timeout "$limit" python -I run.py
    status=$?;;
  unshare)
    (cd "$work" && capped timeout "$limit" unshare -rn python3 -I run.py)
    status=$?;;
  *) echo "error: unknown PHYSICS_SANDBOX=$mode"; exit 2;;
esac
echo "run: exit $status after $(( $(date +%s) - start )) s ($mode sandbox$note)"
if [ "$(wc -c < "$out")" -ge "$max_out" ]; then echo "not reproduced: more than $((max_out / 1000000)) MB of output (print the result on the last line, and progress to stderr)"; exit 1; fi
if [ "$status" -eq 124 ] || [ "$status" -eq 137 ]; then echo "not reproduced: the program did not finish within $limit s"; exit 1; fi
if [ "$status" -ne 0 ]; then echo "not reproduced: the program failed"; tail -n 20 "$work/stderr.txt" | cut -c1-300; exit 1; fi
# PHYSICS_OUTPUT_LINE=<file>: also keep the last non-empty output line (at most 64 KB), the one the claim is compared
# with, for the trusted stage (tools/physics_merge.py re-compares it with claim.json; it never runs the program)
if [ -n "${PHYSICS_OUTPUT_LINE:-}" ]; then
  awk 'NF { last = $0 } END { printf "%s\n", last }' "$out" | head -c 65536 > "$PHYSICS_OUTPUT_LINE"
fi
python3 -I "$here/physics_claim.py" "$dir/claim.json" "$out"
