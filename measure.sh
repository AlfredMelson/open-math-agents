# Run inside the check's scope, outside the sandbox. Never read or change the submitted bytes.
set -eu
d=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$d/memory.max")" = 6442450944
test "$(cat "$d/memory.swap.max")" = 0
test "$(cat "$d/memory.oom.group")" = 1
rc=0
"$@" || rc=$?
{
 echo "peak $(cat "$d/memory.peak")"
 cat "$d/memory.events"
 cat "$d/cpu.stat"
 cat "$d/io.stat"
} > "$PWD/counters"
exit "$rc"
