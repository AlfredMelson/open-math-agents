"""Generate pins from trusted Git objects, or run one check inside the private image."""
import base64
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


def contract(verdict, path, module, goal):
    if (verdict.get("file") != path or verdict.get("problem") != Path(path).stem or
            verdict.get("imports") != module or verdict.get("target") != goal or
            verdict.get("ok") is not True or verdict.get("errors") != [] or verdict.get("skipAxiomsOf") or
            (module.startswith("OMAReductions.") and verdict.get("polarity") != "proof")):
        return False
    if path.startswith("reductions/"):
        theorem = "OMA.R_" + re.sub("[^a-zA-Z0-9]", "_", Path(path).stem) + ".main"
        hypotheses = verdict.get("hypotheses")
        if (verdict.get("type") != "reduction" or verdict.get("theorem") != theorem
                or verdict.get("module") != "OMAReductions." + theorem.split(".")[1]
                or verdict.get("polarity") != "proof" or not isinstance(hypotheses, list)
                or not 2 <= len(hypotheses) <= 4 or not all(isinstance(h, str) and h.strip() for h in hypotheses)):
            return False
    else:
        theorem = {"proof": "OMA.solution", "disproof": "OMA.disproof"}.get(verdict.get("polarity"))
        kind = "step" if module.startswith("OMAReductions.") else "proof"
        if not theorem or verdict.get("type") != kind or verdict.get("theorem") != theorem:
            return False
    return True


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
    if not contract(verdict, path, module, goal):
        return "retry"
    if rejected:
        return "invalid" if verdict.get("reason", "").startswith("uses forbidden axioms: ") else "retry"
    if verdict.get("reason") != "kernel accepted; axioms within propext, Classical.choice, Quot.sound":
        return "retry"
    return "verified"


def verify(job, trusted, fc, tmp, path_env, *, proof=None, export=False):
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
    # Independently re-derive the exact job contract. The replay container
    # never runs submitted code, lake build, or the producer's lint/verdict.
    lint = subprocess.run(["python3", "-I", "tools/lint.py", path, "data/catalog.json"],
                          stdout=subprocess.PIPE, timeout=120, **options)
    if lint.returncode:
        return "review" if lint.returncode == 1 and lint.stdout else "retry"
    spec = json.loads(lint.stdout)
    if not contract(spec, path, module, goal):
        return "review"
    env.update(SHIELD_THEOREM=spec["theorem"], SHIELD_DATA=str(tmp / "certificate"))
    if proof is not None:
        result = replay(proof, spec, trusted, fc, tmp, env)
        # Replay binds a goal, not the source of the term. Never infer the
        # exact reduction premises or a length improvement from a producer.
        if result == "verified" and (old.exists() or spec["type"] == "reduction"):
            return "review"
        return result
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
    decision = classify(verdict, run.returncode, path, module, goal)
    if not export or decision != "verified":
        return decision
    # Even a successful checker is untrusted. Emit proof data for a new
    # container, never a compiled module, executable or producer-supplied path.
    source = build / "ShieldExport.lean"
    source.write_bytes(content + b"\n" + Path(__file__).with_name("worker-export.lean").read_bytes())
    flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if spec["type"] == "reduction" else []
    run = subprocess.run(["lake", "env", "lean", *flags, source.name], env=env, cwd=build, timeout=1800,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if run.returncode:
        return "review" if run.returncode == 1 else "retry"
    with (tmp / "certificate").open("rb") as f:
        data = f.read(MAX_PROOF + 1)
    return data if 0 < len(data) <= MAX_PROOF else "review"


MAX_PROOF = 8 * 1024 * 1024


def replay(proof, spec, trusted, fc, tmp, env):
    """The trusted invocation reads source only as data for lint and prooflen."""
    if not 0 < len(proof) <= MAX_PROOF:
        return "review"
    module = spec["imports"]
    thm = spec["theorem"]
    goal = spec["target"].replace("type_of% @", "@", 1)
    hypotheses = []
    kind = spec["polarity"]
    if spec["type"] == "reduction":
        kind = "reduction"
        hypotheses = [thm.removesuffix(".main") + f".H{i + 1}" for i in range(len(spec["hypotheses"]))]
    # A strict identifier subset of check.sh. No untrusted syntax can
    # enter the trusted Lean program, including comments and command names.
    if not all(re.fullmatch(r"[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)*", n)
               for n in [module, thm, goal.removeprefix("@"), *hypotheses]):
        return "review"
    upstream = json.loads((trusted / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"]
    have = subprocess.check_output(["git", "-c", f"safe.directory={fc}", "-C", fc, "rev-parse", "HEAD"],
                                   env=env, stderr=subprocess.DEVNULL, timeout=10)
    if have.strip() != upstream.encode():
        return "retry"
    library = fc / ".lake/build/lib/lean"
    rel = module.replace(".", "/")
    if not (library / (rel + ".olean")).is_file():
        return "retry"
    for prefix, directory in (("OMAStatements.S_", "statements"), ("OMAReductions.R_", "reductions")):
        if module.startswith(prefix):
            source, = [p for p in (trusted / directory).glob("*.lean")
                       if prefix + re.sub("[^a-zA-Z0-9]", "_", p.stem) == module]
            if (fc / (rel + ".lean")).read_bytes() != source.read_bytes():
                return "retry"
    # Only immutable image paths. No current directory, scratch or producer cache.
    paths = [library, *sorted((fc / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    env["SHIELD_FORBIDDEN"] = goal[1:] if goal.startswith("@") else ""
    env["SHIELD_HYPOTHESES"] = " ".join(hypotheses)
    (tmp / "certificate").write_bytes(proof)
    script = tmp / "ShieldReplay.lean"
    guard = (trusted / "tools/oma_guard.lean").read_text()
    decoder = Path(__file__).with_name("worker-replay.lean").read_text()
    command = " ".join(["#oma_guard", kind, thm, goal, *hypotheses])
    script.write_text(f"import {module}\n{guard}\n{decoder}\n{command}\n")
    result = subprocess.run(["lean", "-DElab.async=false", script], cwd=fc, env=env, timeout=400,
                            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    if result.returncode:
        return "review" if result.returncode == 1 else "retry"
    return "verified" if result.stdout.splitlines().count(b"OMA guard: ok") == 1 else "retry"


def constrained(root=Path("/"), uid=65534):
    """Refuse a runtime that silently discarded requested limits. Also checked at provisioning."""
    status = dict(line.split(":", 1) for line in (root / "proc/self/status").read_text().splitlines())
    if (int(status["NoNewPrivs"]) != 1 or int(status["Seccomp"]) != 2 or
            int(status["CapEff"], 16) != 0 or int(status["Uid"].split()[1]) != uid):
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
    swap = (cgroup / "memory.swap.max").read_text().strip()
    # Docker can omit the cgroup setting entirely on a swapless kernel.
    # Require independent kernel evidence in that case, never infer from a flag.
    if swap == "max":
        swaps = (root / "proc/swaps").read_text().splitlines()
        if (len(swaps) != 1 or not swaps[0].startswith("Filename") or
                not re.search(r"^SwapTotal:\s+0 kB$", (root / "proc/meminfo").read_text(), re.M) or
                int((cgroup / "memory.swap.current").read_text()) != 0):
            return False
    elif swap != "0":
        return False
    return (0 < quota <= 2 * period and 0 < int((cgroup / "memory.max").read_text()) <= 8 * 1024**3 and
            0 < int((cgroup / "pids.max").read_text()) <= 128)


def main():
    if len(sys.argv) > 3 and sys.argv[1] == "targets":
        print(json.dumps(git_pins(sys.argv[2], sys.argv[3:])))
        return 0
    if sys.argv[1:] not in (["run"], ["replay"]):
        return 2
    validating = sys.argv[1] == "replay"
    if not constrained(uid=65533 if validating else 65534):
        return 74
    os.umask(0o077)
    limit = (24 if validating else 12) * 1024 * 1024
    payload = sys.stdin.buffer.read(limit + 1)
    if len(payload) > limit:
        return 74
    job, proof = json.loads(payload), None
    if validating:
        proof = base64.b64decode(job["proof"], validate=True)
        challenge, job = job["challenge"], job["input"]
    with tempfile.TemporaryDirectory(dir="/tmp") as work:
        result = verify(job, Path("/opt/oma"), Path("/opt/fc"), Path(work),
                        "/opt/lean/bin:/usr/bin:/bin", proof=proof, export=not validating)
    if validating and result == "verified":
        response = hashlib.sha256((challenge + hashlib.sha256(proof).hexdigest()).encode()).hexdigest()
        sys.stdout.write(response)
        return 71
    if not validating and isinstance(result, bytes):
        sys.stdout.buffer.write(result)
        return 71
    return {"invalid": 72, "review": 73}.get(result, 74)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        sys.exit(74)  # No compiler diagnostics, input or exception detail in worker logs.
