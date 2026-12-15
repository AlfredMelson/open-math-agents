set -euo pipefail
W=$PWD
BC=$W/state
WS=$W/root
F=$(cat file)
source <(sed '/^case "\$CMD" in/,$d' "$WS/tools/batch_check.sh")
lint_in_sandbox "$W" "$F" || { cat lint.log; exit 1; }
if jq -e '.ok' out/lint.json >/dev/null; then
  mv out/lint.json lint.json
  sandbox "$W" require-cap || exit 1
  test -s times && test -e state/cap.ok && test ! -e state/cap.no || exit 1
else
  cp out/lint.json verdict.json
  echo "lint=$(cat lint.wall)" >times
fi
