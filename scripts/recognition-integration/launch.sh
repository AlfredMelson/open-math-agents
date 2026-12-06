#!/bin/sh
set -eu
umask 077
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/../.." && pwd)
node_bin=$(command -v node)
python_bin=$(command -v python3)
mode=${1:-enabled}
case "$mode" in enabled|disabled) ;; *) echo "Use enabled or disabled." >&2; exit 2 ;; esac
revision=$(git -C "$root" rev-parse --verify "HEAD^{commit}")
modules=${LTS_REVIEW_MODULES:-"$root/node_modules"}
site_port=${LTS_REVIEW_PORT:-8826}
reader_port=${LTS_REVIEW_READER_PORT:-8852}
desk_port=${LTS_REVIEW_DESK_PORT:-8850}
if [ "$site_port" = "$desk_port" ] || [ "$site_port" = "$reader_port" ] || [ "$desk_port" = "$reader_port" ]; then
  echo "Use three separate loopback ports." >&2
  exit 2
fi
for port in "$site_port" "$reader_port" "$desk_port"; do
  case "$port" in [1-9][0-9][0-9][0-9]|[1-9][0-9][0-9][0-9][0-9]) ;; *) exit 2 ;; esac
  [ "$port" -le 65535 ] || exit 2
  if /usr/bin/nc -z 127.0.0.1 "$port"; then echo "Loopback port $port is already in use." >&2; exit 2; fi
done
if [ ! -x /usr/bin/sandbox-exec ] || [ ! -f "$modules/vite/package.json" ]; then
  echo "This launcher needs macOS sandbox-exec and installed dependencies from package-lock.json." >&2
  exit 2
fi
if [ "$mode" = enabled ]; then
  : "${CPV1_PG_BINDIR:?Set CPV1_PG_BINDIR to existing PostgreSQL 16 binaries}"
  test -x "$CPV1_PG_BINDIR/initdb"
fi
scratch=$(mktemp -d /private/tmp/lts-integrated-review.XXXXXX)
site="$scratch/site"
mkdir "$site"
archive="$scratch/source.tar"
GIT_NO_LAZY_FETCH=1 git -C "$root" archive "$revision" -o "$archive" -- \
  app components lib scripts types worker public content supabase/pending-review tests/certificate-fixture.mjs tests/fixtures/recognition-mathematical-cases.mjs tests/fixtures/recognition-mathematical-lifecycle.mjs \
  tools/prooflen.py package.json package-lock.json tsconfig.json vite.config.ts next.config.mjs cloudflare.config.ts
tar -xf "$archive" -C "$site"
harness="$site/scripts/recognition-integration"
reader_pid=
desk_pid=
site_pid=
finish() {
  for pid in "$site_pid" "$desk_pid" "$reader_pid"; do
    if [ -n "$pid" ]; then kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true; fi
  done
  "$python_bin" -c 'from pathlib import Path; import shutil,sys; p=Path(sys.argv[1]); assert p.parent==Path("/private/tmp") and p.name.startswith("lts-integrated-review."); shutil.rmtree(p)' "$scratch"
}
trap finish EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
sandbox() {
  /usr/bin/sandbox-exec -f "$harness/loopback.sb" /usr/bin/env -i PATH="$(dirname "$node_bin"):/usr/bin:/bin" TMPDIR=/tmp LANG=en_US.UTF-8     CLOUDFLARE_VITE_FORCE_LOCAL=true NEXT_TELEMETRY_DISABLED=1 "$@"
}
if [ "$mode" = enabled ]; then
  token_path="$scratch/reader-token"
  (exec /usr/bin/sandbox-exec -f "$harness/loopback.sb" /usr/bin/env -i PATH=/usr/bin:/bin "$python_bin" -B "$harness/review_service.py"     --port "$reader_port" --token-file "$token_path" --scratch "$scratch/database" --pg-bin "$CPV1_PG_BINDIR" --node "$node_bin") >"$scratch/service.log" 2>&1 &
  reader_pid=$!
  attempt=0
  until [ -s "$token_path" ]; do
    attempt=$((attempt + 1))
    if [ "$attempt" -ge 60 ] || ! kill -0 "$reader_pid" 2>/dev/null; then cat "$scratch/service.log" >&2; exit 1; fi
    sleep 1
  done
  sandbox "$node_bin" "$harness/prepare.mjs" "$site" "http://127.0.0.1:$site_port" "$desk_port" "$modules" "$reader_port" "$token_path"
else
  sandbox "$node_bin" "$harness/prepare.mjs" "$site" "http://127.0.0.1:$site_port" "$desk_port" "$modules"
fi
cd "$site"
sandbox "$node_bin" scripts/build_statements.mjs
sandbox "$node_bin" scripts/build_data.mjs
sandbox "$node_bin" node_modules/vite/bin/vite.js build >"$scratch/build.log" 2>&1 || { tail -60 "$scratch/build.log" >&2; exit 1; }
sandbox "$node_bin" node_modules/typescript/bin/tsc --noEmit --incremental false
(exec /usr/bin/sandbox-exec -f "$harness/loopback.sb" /usr/bin/env -i PATH=/usr/bin:/bin "$node_bin" "$harness/legacy-desk.mjs") >"$scratch/desk.log" 2>&1 &
desk_pid=$!
(exec /usr/bin/sandbox-exec -f "$harness/loopback.sb" /usr/bin/env -i PATH="$(dirname "$node_bin"):/usr/bin:/bin" CLOUDFLARE_VITE_FORCE_LOCAL=true NEXT_TELEMETRY_DISABLED=1   "$node_bin" node_modules/vite/bin/vite.js preview --host 127.0.0.1 --port "$site_port" --strictPort) >"$scratch/native.log" 2>&1 &
site_pid=$!
attempt=0
until /usr/bin/curl --noproxy '*' -fsS "http://127.0.0.1:$site_port/cdn-cgi/local/explorer/api/d1/database" >/dev/null 2>&1 &&
      /usr/bin/curl --noproxy '*' -fsS "http://127.0.0.1:$desk_port/fixture" >/dev/null 2>&1; do
  attempt=$((attempt + 1))
  if [ "$attempt" -ge 60 ] || ! kill -0 "$site_pid" "$desk_pid" 2>/dev/null; then cat "$scratch/native.log" "$scratch/desk.log" >&2; exit 1; fi
  sleep 1
done
sandbox "$node_bin" scripts/seed_d1.mjs --local "http://127.0.0.1:$site_port"
sandbox "$node_bin" scripts/seed_d1.mjs --local "http://127.0.0.1:$site_port" --part mo
if [ -n "$reader_pid" ]; then cat "$scratch/service.log"; printf 'Shadow publisher PID %s\n' "$reader_pid"; fi
printf 'Native %s review of %s is at http://127.0.0.1:%s/\n' "$mode" "$revision" "$site_port"
wait "$site_pid"
