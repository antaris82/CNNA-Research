"""Rebuild the indexed drafts outside the repository and check their joint Lean environment."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from collections import Counter

here = Path(__file__).resolve().parent
repo = Path.cwd()
allowed = ("[]", "[propext]", "[Quot.sound]", "[propext, Quot.sound]")


def fail_if(condition, note):
    if condition:
        raise RuntimeError(note)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    with (here / "sources.tsv").open(encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    files = {}
    for row in rows:
        path = (repo / row["source"]).resolve()
        name = path.stem
        fail_if(not path.is_relative_to(repo / "knowledge/reports") or
                not re.fullmatch(r"[a-zA-Z0-9_]+Draft\.lean", path.name), path)
        fail_if(name in files or digest(path) != row["sha256"], name)
        imports = re.findall(r"^(?:(?:public|private|meta) )?import\s+(\S+)", path.read_text(), re.M)
        for dep in imports:
            fail_if(dep.endswith("Draft") and dep not in files, (name, dep))
            fail_if(dep.startswith(("Mathlib", "Bridge.", "FoilCandidate.", "Lean")), (name, dep))
        files[name] = path
    fail_if(not files, "empty index")
    return files


def probe(files, out, env):
    code = "import Lean\n" + "".join(f"import {n}\n" for n in files)
    path = out / "Joint.lean"
    path.write_text(code + (here / "check.lean.txt").read_text())
    output = subprocess.check_output(["lean", str(path)], env=env, text=True)
    lines = output.splitlines()
    fail_if(not lines or lines[-1] != f"COUNT\t{len(lines)-1}", "invalid count")
    rows = [line.split("\t") for line in lines[:-1]]
    fail_if(any(len(r) != 4 or r[3] not in allowed for r in rows), "unexpected output")
    modules = Counter(r[0] for r in rows)
    fail_if(set(modules) != set(files), set(modules) ^ set(files))
    fail_if(len({r[1] for r in rows}) != len(rows), "duplicate printed constant")
    return dict(lean=subprocess.check_output(["lean", "--version"], text=True).split(",")[0].split()[-1],
                sources_sha256=digest(here / "sources.tsv"),
                modules=len(modules), declarations=len(rows),
                axioms=dict(Counter(r[3] for r in rows)),
                census_sha256=hashlib.sha256(output.encode()).hexdigest())


def main():
    files = sources()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        fail_if(out.is_relative_to(repo), "set TMPDIR outside the repository")
        env = os.environ.copy()
        env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
        for name, path in files.items():
            subprocess.run(["lean", "-R", str(path.parent), "-o", str(out / f"{name}.olean"), str(path)],
                           check=True, env=env)
        result = probe(files, out, env)
        print(json.dumps(result, indent=2, sort_keys=True))
        fail_if(result != json.loads((here / "result.json").read_text()), "census changed")


if __name__ == "__main__":
    main()
