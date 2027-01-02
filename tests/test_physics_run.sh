#!/bin/bash
# Tests of tools/physics_run.sh in its local sandbox (unshare -rn: no network). Skipped where unprivileged user
# namespaces are not allowed (e.g. GitHub's Ubuntu 24.04 runners); the Docker mode is the one CI uses and needs a daemon.
# Every program here is an EXAMPLE for the test, not a physics computation.
# The large class (PHYSICS_CLASS=large) is tested first, with stand-ins for docker and curl (no container, no network, no
# user namespace: these cases run everywhere), then in the unshare sandbox with the others.
# Run: bash tests/test_physics_run.sh
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
run="$here/tools/physics_run.sh"
fail=0
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
case_dir() { mkdir -p "$t/$1"; printf '%s\n' "$2" > "$t/$1/run.py"; printf '%s\n' "$3" > "$t/$1/claim.json"; echo "$t/$1"; }

# --- the large class, with stand-ins ---------------------------------------------------------------------------------
# docker: "info" and "image inspect" succeed; "run" notes its arguments and runs run.py, with the files of its -v
# options, in a folder of its own. curl: notes its arguments; answers a github.com address as $CURL_ANSWER says (GitHub's
# redirect to its release storage by default) and any other address with the file $CURL_BODY.
mkdir -p "$t/bin"
cat > "$t/bin/docker" <<'EOF'
#!/bin/bash
case "${1:-}" in
  info|image) exit 0;;
  run) printf '%s\n' "$*" >> "$DOCKER_LOG"
    d=$(mktemp -d); prev=
    for a in "$@"; do
      if [ "$prev" = -v ]; then src=${a%%:*}; rest=${a#*:}; cp "$src" "$d/$(basename "${rest%%:*}")"; fi
      prev=$a
    done
    cd "$d" && python3 -I run.py; s=$?; rm -rf "$d"; exit "$s";;
esac
exit 1
EOF
cat > "$t/bin/curl" <<'EOF'
#!/bin/bash
printf '%s\n' "$*" >> "$CURL_LOG"
case "${!#}" in
  https://github.com/*) printf '%s' "${CURL_ANSWER-302 https://release-assets.githubusercontent.com/example/asset?sig=EXAMPLE}";;
  *) cat "$CURL_BODY";;
esac
EOF
chmod +x "$t/bin/docker" "$t/bin/curl"
export DOCKER_LOG="$t/docker.log" CURL_LOG="$t/curl.log" CURL_BODY="$t/cert.bin"
for _ in $(seq 1 40); do echo "EXAMPLE ONLY: a certificate for the test, not a computation"; done > "$t/cert.bin"
sha=$(sha256sum < "$t/cert.bin" | cut -c1-64); size=$(wc -c < "$t/cert.bin")
ADDRESS=https://github.com/example-owner/example-repo/releases/download/v1.0/example.bin
manifest() { printf '{"repository": "%s", "tag": "v1.0", "asset": "example.bin", "sha256": "%s", "size": %s}\n' "${3:-example-owner/example-repo}" "${1:-$sha}" "${2:-$size}"; }
READS="import hashlib
assert hashlib.sha256(open('certificate.bin', 'rb').read()).hexdigest() == '$sha', 'EXAMPLE: not the certificate'
print('{\"interval\": [\"1/3\", \"1/2\"]}')"
NEEDS_NONE="import os
assert not os.path.exists('certificate.bin'), 'EXAMPLE: a certificate in the default class'
print('{\"interval\": [\"1/3\", \"1/2\"]}')"
large() {  # name, expected exit status, text the output must contain, folder; the output is kept in $out
  : > "$DOCKER_LOG"; : > "$CURL_LOG"
  out=$(PATH="$t/bin:$PATH" PHYSICS_SANDBOX=docker bash "$run" "$4" 2>&1); local status=$?
  if [ "$status" -eq "$2" ] && grep -qF -- "$3" <<<"$out"; then echo "ok   $1"; else echo "FAIL $1 (exit $status): $out" | head -5; fail=$((fail + 1)); fi
}
also() { if eval "$2"; then echo "ok   $1"; else echo "FAIL $1"; { echo "$out"; cat "$DOCKER_LOG" "$CURL_LOG"; } | head -8; fail=$((fail + 1)); fi; }
d=$(case_dir dflt "$NEEDS_NONE" '{"interval": ["0", "1"]}'); manifest > "$d/certificate.json"
PHYSICS_CERTIFICATE="$t/cert.bin" large "default class: unchanged, and a certificate.json changes nothing" 0 "certified" "$d"
also "default class: one CPU, 2 GB, 10 minutes, no network, run.py alone; nothing downloaded" \
  'grep -qF -- "--network none --cpus 1 --memory 2g --memory-swap 2g --pids-limit 128 " "$DOCKER_LOG" && grep -q " timeout 600 python -I run.py$" "$DOCKER_LOG" &&
   ! grep -q certificate "$DOCKER_LOG" && [ ! -s "$CURL_LOG" ] && grep -qF "(docker sandbox)" <<<"$out" && ! grep -q "^certificate:" <<<"$out"'
d=$(case_dir lg "$READS" '{"interval": ["0", "1"]}'); manifest > "$d/certificate.json"
PHYSICS_CLASS=large large "large class: the harness downloads the certificate, the program reads it" 0 "certified" "$d"
also "large class: 4 CPUs, 12 GB, 40 minutes, still no network; the certificate is a read-only file next to run.py" \
  'grep -qF -- "--network none --cpus 4 --memory 12g --memory-swap 12g --pids-limit 128 " "$DOCKER_LOG" && grep -q " timeout 2400 python -I run.py$" "$DOCKER_LOG" &&
   grep -qF "/certificate.bin:/work/certificate.bin:ro " "$DOCKER_LOG" && grep -qF "(docker sandbox, large class)" <<<"$out" &&
   grep -qF "certificate: $size bytes, SHA-256 $sha, from $ADDRESS" <<<"$out"'
also "large class: two requests, the release asset's address then GitHub's storage; https only, no redirect followed, nothing else sent" \
  '[ "$(wc -l < "$CURL_LOG")" -eq 2 ] && sed -n 1p "$CURL_LOG" | grep -q " $ADDRESS$" && sed -n 2p "$CURL_LOG" | grep -q " https://release-assets.githubusercontent.com/example/asset?sig=EXAMPLE$" &&
   [ "$(grep -c -- "^-q -sS --globoff --proto =https --max-redirs 0 " "$CURL_LOG")" -eq 2 ] && ! grep -qiE -- "(^| )(-L|--location|-H|--header|-u|--user|-b|--cookie|-d|--data|-T|-F|--netrc|-K|--config)( |$)|token|authorization" "$CURL_LOG"'
CURL_ANSWER="302 https://example.org/asset" PHYSICS_CLASS=large large "large class: a redirect that is not GitHub's release storage is refused" 1 "not an asset of a public GitHub release" "$d"
also "large class: then nothing is downloaded and the program does not run" '[ "$(wc -l < "$CURL_LOG")" -eq 1 ] && [ ! -s "$DOCKER_LOG" ] && ! grep -qF "run: exit" <<<"$out"'
CURL_ANSWER="302 https://release-assets.githubusercontent.com.example.org/asset" PHYSICS_CLASS=large large "large class: a host that only starts like GitHub's is refused" 1 "not an asset" "$d"
CURL_ANSWER="404 " PHYSICS_CLASS=large large "large class: no such asset (or a private repository) is refused" 1 "not an asset of a public GitHub release (answer: 404)" "$d"
CURL_ANSWER="200 " PHYSICS_CLASS=large large "large class: an answer without GitHub's redirect is refused" 1 "not an asset" "$d"
{ cat "$t/cert.bin"; echo "EXAMPLE ONLY: one more line"; } > "$t/longer.bin"
CURL_BODY="$t/longer.bin" PHYSICS_CLASS=large large "large class: a download larger than the written size is refused" 1 "is not the $size bytes" "$d"
also "large class: then the program does not run" '[ ! -s "$DOCKER_LOG" ] && ! grep -qF "run: exit" <<<"$out"'
tr E F < "$t/cert.bin" > "$t/other.bin"
CURL_BODY="$t/other.bin" PHYSICS_CLASS=large large "large class: a file of the right size with another SHA-256 is refused" 1 "SHA-256 is not the one" "$d"
also "large class: then the program does not run" '[ ! -s "$DOCKER_LOG" ] && ! grep -qF "run: exit" <<<"$out"'
PHYSICS_CERTIFICATE="$t/cert.bin" PHYSICS_CLASS=large large "large class: a local copy (PHYSICS_CERTIFICATE) is checked the same way" 0 "certified" "$d"
also "large class: a local copy is not downloaded" '[ ! -s "$CURL_LOG" ]'
PHYSICS_CERTIFICATE="$t/other.bin" PHYSICS_CLASS=large large "large class: a local copy with another SHA-256 is refused" 1 "SHA-256 is not the one" "$d"
d=$(case_dir lgbad "$READS" '{"interval": ["0", "1"]}'); manifest "" "" "example-owner/example-repo/../../other" > "$d/certificate.json"
PHYSICS_CLASS=large large "large class: a certificate.json that names anything but a release asset is refused" 1 "refused: certificate.json: repository" "$d"
also "large class: then no request is made" '[ ! -s "$CURL_LOG" ] && [ ! -s "$DOCKER_LOG" ]'
manifest "" $((512000000 + 1)) > "$d/certificate.json"
PHYSICS_CLASS=large large "large class: more than 512 MB is refused before any request" 1 "refused: certificate.json: size" "$d"
also "large class: then no request is made" '[ ! -s "$CURL_LOG" ]'
rm "$d/certificate.json"; ln -s "$t/lg/certificate.json" "$d/certificate.json"
PHYSICS_CLASS=large large "large class: a certificate.json that is a symbolic link is refused" 1 "symbolic links" "$d"
d=$(case_dir lgnone "$NEEDS_NONE" '{"interval": ["0", "1"]}')
PHYSICS_CLASS=large large "large class: without certificate.json, no data file and no request" 0 "certified" "$d"
also "large class: without certificate.json, only run.py is shown" '! grep -q certificate "$DOCKER_LOG" && [ ! -s "$CURL_LOG" ] && grep -qF -- "--cpus 4 --memory 12g" "$DOCKER_LOG"'
PHYSICS_CLASS=huge large "an unknown class runs nothing" 2 "unknown PHYSICS_CLASS" "$d"
also "an unknown class runs nothing (no container)" '[ ! -s "$DOCKER_LOG" ]'

# --- the unshare sandbox ---------------------------------------------------------------------------------------------
if ! unshare -rn true 2>/dev/null; then
  echo "skip: unshare -rn is not allowed here (the cases above ran)"
  echo; [ "$fail" -eq 0 ] && echo "all passed" || echo "FAILED ($fail)"
  exit $((fail > 0))
fi
check() {  # name, expected exit status, text the output must contain, folder
  local out status
  out=$(PHYSICS_SANDBOX=unshare PHYSICS_TIMEOUT=${TO:-60} bash "$run" "$4" 2>&1); status=$?
  if [ "$status" -eq "$2" ] && grep -qF -- "$3" <<<"$out"; then echo "ok   $1"; else echo "FAIL $1 (exit $status): $out" | head -5; fail=$((fail + 1)); fi
}
d=$(case_dir ok 'print("progress"); print("{\"interval\": [\"1/3\", \"1/2\"]}")' '{"interval": ["0", "1"]}')
check "certified claim that holds" 0 "certified" "$d"
d=$(case_dir line 'print("progress"); print("{\"interval\": [\"1/3\", \"1/2\"]}"); print("   ")' '{"interval": ["0", "1"]}')
PHYSICS_OUTPUT_LINE="$t/line.txt" check "the last output line is kept for the trusted stage" 0 "certified" "$d"
if [ "$(cat "$t/line.txt")" = '{"interval": ["1/3", "1/2"]}' ]; then echo "ok   output line content"; else echo "FAIL output line content: $(cat "$t/line.txt")"; fail=$((fail + 1)); fi
d=$(case_dir out 'print("{\"interval\": [\"1/3\", \"2\"]}")' '{"interval": ["0", "1"]}')
check "interval outside the claim" 1 "not" "$d"
d=$(case_dir crash 'raise SystemExit("EXAMPLE failure")' '{"interval": ["0", "1"]}')
check "a failing program is not reproduced" 1 "the program failed" "$d"
d=$(case_dir net 'import socket
socket.create_connection(("1.1.1.1", 53), timeout=3)
print("{\"interval\": [\"0\", \"1\"]}")' '{"interval": ["0", "1"]}')
check "no network in the sandbox" 1 "the program failed" "$d"
d=$(case_dir slow 'import time; time.sleep(30)' '{"interval": ["0", "1"]}')
TO=2 check "time limit" 1 "did not finish" "$d"
d=$(case_dir big 'import sys
for _ in range(3000): sys.stdout.write("x" * 1000 + "\n")
print("{\"interval\": [\"0\", \"1\"]}")' '{"interval": ["0", "1"]}')
check "more than 1 MB of output is refused" 1 "MB of output" "$d"
d=$(case_dir noisy 'import sys
for _ in range(3000): sys.stderr.write("y" * 1000 + "\n")
print("{\"interval\": [\"1/3\", \"1/2\"]}")' '{"interval": ["0", "1"]}')
check "error output is capped and does not matter" 0 "certified" "$d"
mkdir -p "$t/link"; ln -s /etc/hostname "$t/link/run.py"; echo '{"interval": ["0", "1"]}' > "$t/link/claim.json"
check "symbolic links are refused" 1 "symbolic links" "$t/link"
check "a folder without run.py is refused" 1 "needs run.py" "$t"
# the large class in this sandbox: the certificate is there (a local copy: no download), the program still has no network
d=$(case_dir ulg "$READS" '{"interval": ["0", "1"]}'); manifest > "$d/certificate.json"
PHYSICS_CLASS=large PHYSICS_CERTIFICATE="$t/cert.bin" check "large class: the program reads the certificate" 0 "certified" "$d"
PHYSICS_CLASS=large PHYSICS_CERTIFICATE="$t/other.bin" check "large class: another file than the written SHA-256 never reaches the program" 1 "SHA-256 is not the one" "$d"
check "default class: the same folder has no certificate (the program fails)" 1 "the program failed" "$d"
d=$(case_dir ulgnet 'import socket
socket.create_connection(("1.1.1.1", 53), timeout=3)
print("{\"interval\": [\"0\", \"1\"]}")' '{"interval": ["0", "1"]}'); manifest > "$d/certificate.json"
PHYSICS_CLASS=large PHYSICS_CERTIFICATE="$t/cert.bin" check "large class: no network in the sandbox" 1 "the program failed" "$d"
d=$(case_dir ulgslow 'import time; time.sleep(30)' '{"interval": ["0", "1"]}')
TO=2 PHYSICS_CLASS=large check "large class: time limit" 1 "did not finish" "$d"
# without PHYSICS_SANDBOX and without a working Docker, nothing runs (never a silent fallback to the weaker unshare mode)
mkdir -p "$t/nodocker-bin"; printf '#!/bin/sh\nexit 1\n' > "$t/nodocker-bin/docker"; chmod +x "$t/nodocker-bin/docker"
d=$(case_dir nodocker 'print("{\"interval\": [\"0\", \"1\"]}")' '{"interval": ["0", "1"]}')
out=$(PATH="$t/nodocker-bin:$PATH" PHYSICS_SANDBOX= bash "$run" "$d" 2>&1); status=$?
if [ "$status" -eq 2 ] && grep -qF "Docker is not available" <<<"$out" && ! grep -qF "run: exit" <<<"$out"; then echo "ok   no silent unshare fallback"
else echo "FAIL no silent unshare fallback (exit $status): $out" | head -5; fail=$((fail + 1)); fi
echo; [ "$fail" -eq 0 ] && echo "all passed" || echo "FAILED ($fail)"
exit $((fail > 0))
