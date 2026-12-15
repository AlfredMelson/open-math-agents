set -euo pipefail
test "${OMA_NO_LOCAL_CHECKS:-0}" = 0
test -e /sys/fs/cgroup/cgroup.controllers
cap=(sudo -n systemd-run --quiet --scope -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)")
"${cap[@]}" -p MemoryMax=6G -- bash -ec '
 dir=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
 for f in memory.max memory.swap.max memory.oom.group; do echo "$f=$(cat "$dir/$f")"; done
 test "$(cat "$dir/memory.max")" = 6442450944
 test "$(cat "$dir/memory.swap.max")" = 0
 test "$(cat "$dir/memory.oom.group")" = 1
 bwrap --unshare-all --die-with-parent --clearenv --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 --proc /proc --dev /dev --tmpfs /tmp /usr/bin/python3 -I -c "import socket;assert {i[1] for i in socket.if_nameindex()} <= {\"lo\"}"
'
rc=0
"${cap[@]}" -p MemoryMax=64M -- timeout 8 python3 -I -c 'x=bytearray(96*1024*1024)' || rc=$?
echo "Disposable 64 MiB cap denial rc=$rc"
test "$rc" = 137
