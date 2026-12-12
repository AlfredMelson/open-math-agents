"""Generate pins from trusted Git objects, or run one check inside the private image."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def digest(*parts):
    return hashlib.sha256(json.dumps(parts, separators=(",", ":"), ensure_ascii=False).encode()).hexdigest()


def pins(base, paths, read):
    """Same calculation at registry creation and inside the image. No contributor input as trust root."""
    if not re.fullmatch("[0-9a-f]{40}", base):
        raise ValueError("base")
    catalog = json.loads(read("data/catalog.json"))
    upstream = catalog["meta"]["upstreamCommit"]
    if not re.fullmatch("[0-9a-f]{40}", upstream):
        raise ValueError("formal-conjectures")
    problems = {p["id"]: p for p in catalog["problems"]}
    if len(problems) != len(catalog["problems"]):
        raise ValueError("duplicate problem")
    for path in paths:
        match = re.fullmatch(r"(proofs|reductions)/([a-zA-Z0-9_][a-zA-Z0-9_.'-]{0,199})\.lean", path)
        if not match or ".." in path:
            raise ValueError("path")
        lane, problem = match.groups()
        if lane == "reductions":
            reduction = re.fullmatch(r"(.+)\.R[1-9]\d?", problem)
            if not reduction:
                raise ValueError("reduction")
            problem = reduction[1]
        if problem in problems:
            p = problems[problem]
            module, goal = p["module"], "type_of% @" + p["decl"]
            source = ["catalogue", module, p["decl"]]
        elif step := re.fullmatch(r"(.+\.R\d{1,2})\.(H[1-4])", problem):
            name = "R_" + re.sub("[^a-zA-Z0-9]", "_", step[1])
            module, goal = "OMAReductions." + name, f"OMA.{name}.{step[2]}"
            source = ["step", step[1], hashlib.sha256(read(f"reductions/{step[1]}.lean")).hexdigest()]
        else:
            name = "S_" + re.sub("[^a-zA-Z0-9]", "_", problem)
            module, goal = "OMAStatements." + name, f"type_of% @OMA.{name}.main"
            source = ["statement", problem, hashlib.sha256(read(f"statements/{problem}.lean")).hexdigest()]
        yield dict(problem=problem, base=base, path=path,
                   statement=digest("LTS/Shield/statement/v1", upstream, source),
                   proposition=digest("LTS/Shield/proposition/v1", problem, module, goal)), module, goal


def git_pins(base, paths):
    def read(path):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "cat-file", "blob", f"{base}:{path}"],
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"}, stderr=subprocess.DEVNULL)
    return [pin for pin, _, _ in pins(base, paths, read)]


def classify(verdict, code, path, module, goal):
    if verdict.get("file") != path or verdict.get("problem") != Path(path).stem:
        return "retry"
    if verdict.get("imports") != module or verdict.get("target") != goal:
        return "retry"
    if verdict.get("skipAxiomsOf") or (module.startswith("OMAReductions.") and verdict.get("polarity") != "proof"):
        return "review"
    rejected = code == 1 and verdict.get("verdict") == "rejected"
    if rejected and verdict.get("reason") in ("does not compile", "compiler reported errors"):
        # A truncated tail cannot distinguish all resource and infrastructure failures.
        return "review"
    if rejected and verdict.get("ok") is False:
        return "review"
    if not rejected and (code != 0 or verdict.get("verdict") != "accepted"):
        return "retry"
    if verdict.get("ok") is not True or verdict.get("errors") != []:
        return "retry"
    if path.startswith("reductions/"):
        theorem = "OMA.R_" + re.sub("[^a-zA-Z0-9]", "_", Path(path).stem) + ".main"
        hypotheses = verdict.get("hypotheses")
        if (verdict.get("type") != "reduction" or verdict.get("theorem") != theorem
                or verdict.get("module") != "OMAReductions." + theorem.split(".")[1]
                or verdict.get("polarity") != "proof" or not isinstance(hypotheses, list)
                or not 2 <= len(hypotheses) <= 4 or not all(isinstance(h, str) and h.strip() for h in hypotheses)):
            return "retry"
    else:
        theorem = {"proof": "OMA.solution", "disproof": "OMA.disproof"}.get(verdict.get("polarity"))
        kind = "step" if module.startswith("OMAReductions.") else "proof"
        if not theorem or verdict.get("type") != kind or verdict.get("theorem") != theorem:
            return "retry"
    if rejected:
        return "invalid" if verdict.get("reason", "").startswith("uses forbidden axioms: ") else "retry"
    if verdict.get("reason") != "kernel accepted; axioms within propext, Classical.choice, Quot.sound":
        return "retry"
    return "verified"


def verify(job, trusted, fc, tmp, path_env):
    # All trusted directories must come from the approved immutable image. tmp is a fresh tmpfs directory.
    path = job["path"]
    base = (trusted / "BASE").read_text().strip()
    (pin, module, goal), = pins(base, [path], lambda name: (trusted / name).read_bytes())
    if pin != {name: job[name] for name in pin}:
        return "review"
    content = job["content"].encode()
    if not content.strip() or len(content) > 1_900_000:
        return "review"
    # Never choose between historical filenames that map to the same sanitized import.
    for prefix, directory in (("OMAStatements.S_", "statements"), ("OMAReductions.R_", "reductions")):
        if module.startswith(prefix):
            names = [p for p in (trusted / directory).glob("*.lean")
                     if prefix + re.sub("[^a-zA-Z0-9]", "_", p.stem) == module]
            if len(names) != 1 or names[0].is_symlink():
                return "review"
    work, build = tmp / "oma", tmp / "fc"
    work.mkdir()
    (work / "proofs").mkdir()
    for name in ("tools", "data", "content", "reductions", "statements"):
        source = trusted / name
        if name == "reductions" and path.startswith("reductions/"):
            (work / name).mkdir()
            for item in source.glob("*.lean"):
                (work / name / item.name).symlink_to(item)
        else:
            (work / name).symlink_to(source)
    old = trusted / path
    if old.exists() and not path.startswith("proofs/"):
        return "review"
    with (work / path).open("xb") as f:
        f.write(content)
    # Sanitized environment even when the image itself has defaults. No upload channel or host secrets.
    env = {"PATH": path_env, "HOME": str(tmp), "LANG": "C.UTF-8", "OMA_FC": str(build), "OMA_LINT_MERGED": "1"}
    options = dict(cwd=work, stdin=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env)
    if old.exists():
        result = subprocess.run(["python3", "-I", "tools/prooflen.py", old, path],
                                stdout=subprocess.PIPE, timeout=30, **options)
        if result.returncode:
            return "retry"
        if not re.fullmatch(rb"shorter \d+ \d+\n", result.stdout):
            return "review"
    # Private project for lake, immutable shared packages. check.sh verifies the FC commit before compiling.
    shutil.copytree(fc, build, symlinks=True, ignore=lambda directory, _: {"packages"}
                    if Path(directory) == fc / ".lake" else set())
    (build / ".lake" / "packages").symlink_to(fc / ".lake" / "packages")
    # Use check.sh's own verdict channel. Never parse Lean output, logs, or timings as a decision.
    with tempfile.NamedTemporaryFile(dir=tmp) as result:
        run = subprocess.run(["bash", "tools/check.sh", path, result.name], stdout=subprocess.DEVNULL,
                             timeout=3300, **options)
        if os.fstat(result.fileno()).st_size > 262144 or (work / path).read_bytes() != content:
            return "retry"
        result.seek(0)
        verdict = json.loads(result.read(262145))
    return classify(verdict, run.returncode, path, module, goal)


def constrained(root=Path("/")):
    """Refuse a runtime that silently discarded requested limits. Also checked at provisioning."""
    status = dict(line.split(":", 1) for line in (root / "proc/self/status").read_text().splitlines())
    if (int(status["NoNewPrivs"]) != 1 or int(status["Seccomp"]) != 2 or
            int(status["CapEff"], 16) != 0 or int(status["Uid"].split()[1]) != 65534):
        return False
    if {p.name for p in (root / "sys/class/net").iterdir()} != {"lo"}:
        return False
    entries = [line.split() for line in (root / "proc/self/mounts").read_text().splitlines()]
    mounts = {e[1]: (e[2], set(e[3].split(","))) for e in entries}
    if ("ro" not in mounts["/"][1] or mounts["/tmp"][0] != "tmpfs" or
            not {"nosuid", "nodev", "noexec"} <= mounts["/tmp"][1]):
        return False
    cgroup = root / "sys/fs/cgroup"
    quota, period = map(int, (cgroup / "cpu.max").read_text().split())
    return (0 < quota <= 2 * period and 0 < int((cgroup / "memory.max").read_text()) <= 8 * 1024**3 and
            int((cgroup / "memory.swap.max").read_text()) == 0 and
            0 < int((cgroup / "pids.max").read_text()) <= 128)


def main():
    if len(sys.argv) > 3 and sys.argv[1] == "targets":
        print(json.dumps(git_pins(sys.argv[2], sys.argv[3:])))
        return 0
    if sys.argv[1:] != ["run"]:
        return 2
    if not constrained():
        return 74
    os.umask(0o077)
    payload = sys.stdin.buffer.read(12 * 1024 * 1024 + 1)
    if len(payload) > 12 * 1024 * 1024:
        return 74
    with tempfile.TemporaryDirectory(dir="/tmp") as work:
        result = verify(json.loads(payload), Path("/opt/oma"), Path("/opt/fc"), Path(work),
                        "/opt/lean/bin:/usr/bin:/bin")
    return {"verified": 71, "invalid": 72, "review": 73}.get(result, 74)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        sys.exit(74)  # No compiler diagnostics, input or exception detail in worker logs.
