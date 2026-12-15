set -euo pipefail
W=$PWD
BC=$W/state
WS=$W/root
F=$(cat file)
measure="$(cd "$(dirname "$0")" && pwd)/measure.sh"
source <(sed -e 's@ timeout -k 30 3400 bwrap @ bash "$measure" timeout -k 30 3400 bwrap @' -e '/^case "\$CMD" in/,$d' "$WS/tools/batch_check.sh")
lint_in_sandbox "$W" "$F" || { cat lint.log; exit 1; }
if jq -e '.ok' out/lint.json >/dev/null; then
  mv out/lint.json lint.json
  sandbox "$W" require-cap || exit 1
  test -s times && test -e state/cap.ok && test ! -e state/cap.no || exit 1
else
  cp out/lint.json verdict.json
  echo "lint=$(cat lint.wall)" >times
fi
if needs_solo_retry "$W" 1; then touch retry; fi
