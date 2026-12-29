from pathlib import Path
import tempfile
import subprocess
import sys
import re
import hashlib
import shutil
import os

here = Path(__file__).resolve().parent
modules = ["EffectiveStar","ResponseReturn","BoundaryPair","OmegaExample","CurrentCut","CurrentMinima","CurrentAngle","CurrentRank","CurrentLine"]
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
root = Path.cwd()
env = dict(os.environ)
env["LEAN_NUM_THREADS"] = "2"
allowed = {"propext", "Quot.sound"}


def run(args, cwd, verbose=True):
    process = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
    if verbose:
        print("$", *args, flush=True)
        if process.stdout:
            print(process.stdout.strip(), flush=True)
        print("exit", process.returncode, flush=True)
    if process.returncode:
        raise RuntimeError(process.stdout[:1500])
    return process.stdout


with tempfile.TemporaryDirectory() as work:
    place = Path(work)
    prior = os.environ["LEAN_PATH"].split(os.pathsep)
    env["LEAN_PATH"] = os.pathsep.join([str(place)] + [str((root / p).resolve()) for p in prior if p])
    run(["git", "rev-parse", "HEAD"], root)
    run(["lean", "--version"], place)
    decls = []
    for module in modules:
        path = here / (module + ".lean")
        src = path.read_text()
        assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|partial|native_decide|classical|Mathlib|simp|simpa)\b", src)
        print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name, flush=True)
        shutil.copyfile(path, place / path.name)
        spaces = []
        for line in src.splitlines():
            if line.startswith("namespace "):
                spaces.extend(line.split()[1].split("."))
            if line.startswith("end "):
                done = line.split()[1].split(".")
                assert spaces[-len(done):] == done, line
                spaces = spaces[:-len(done)]
            m = re.match(r"(theorem|def|structure) ([\w']+)", line)
            if m:
                decls.append((".".join(spaces + [m[2]]), module, m[1]))
        assert not spaces
        run(["lean", "-DwarningAsError=true", "-o", module + ".olean", path.name], place)
        log = run(["leanchecker", "-v", module], place)
        assert "replaying " + module in log
    (place / "AxiomChecks.lean").write_text("".join("import " + x + "\n" for x in modules)
        + "".join("#print axioms " + n + "\n" for n, _, _ in decls))
    lines = run(["lean", "-DwarningAsError=true", "AxiomChecks.lean"], place, False)
    (out / "axioms.log").write_text(lines)
    seen = set()
    for line in lines.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        assert m, line
        dependencies = set(m[2].split(", ")) if m[2] else set()
        assert dependencies <= allowed, line
        seen.add(m[1])
    assert seen == {n for n, _, _ in decls} and len(seen) == len(decls)
    print("AxiomChecks.lean exit 0", len(seen), "profiles",
          sum(k == "theorem" for _, _, k in decls), "theorems")
    (out / "declarations.tsv").write_text("module\tkind\tname\n" + "".join(
        f"{m}\t{k}\t{n}\n" for n, m, k in decls))
    run(["python3", "-B", "check_response.py"], here)
    print("PASS isolated modules", len(modules))
