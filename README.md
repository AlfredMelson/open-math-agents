# Isolated proof-size comparison

Only fictional files run here. On a disposable Ubuntu runner, follow the steps in [.github/workflows/test.yml](.github/workflows/test.yml). The sandbox has no network. Use a throwaway machine because preflight needs sudo, including a possible change to the guest's user namespace settings. The workflow is restricted to this fork and its qualification branch. Never run these steps on a live runner.

The source hashes in [blobs.json](blobs.json) pin the checked inputs. [inputs.py](inputs.py) compares the original and draft lint rules and applies the same two-line change to the short-read-safe bounded reader. It checks the resulting Git blob before running. The check, staging, guard and batch code are copied unchanged. [one.sh](one.sh) inserts a measurement wrapper around the sandbox and checks the runner's retry predicate. The latter asks what would happen with an overlapping check. The replay itself does not schedule retries.

[replay.py](replay.py) compares the two bounded variants in opposite orders on ordinary and synthetic 20% mixed bursts. Each file gets a fresh workspace. Two concurrent slots use 6 GiB per scope and no swap. Repeated paths represent independent jobs. This measures service cost and contention, excluding real queue scheduling, Git fetch, remote service, intake and deployment. Use the ROW records for comparisons. Block counters in GROUP cover the entire guest and require a vda device. Shared mapped files can contribute to multiple process RSS values. The cgroup peak measures memory charged to one scope.

The GitHub workflow is a reproduction recipe. A successful job and its own logs are required to claim a hosted result.
