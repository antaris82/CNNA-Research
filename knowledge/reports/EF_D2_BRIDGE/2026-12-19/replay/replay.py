"""From the repository root, use lake env python3 -B path/to/replay.py NEW_DIR."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

if not __debug__:
    raise RuntimeError("Python optimization disables evidence checks")
root = Path.cwd()
here = Path(__file__).resolve().parent
src = here.parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=False)
env = dict(os.environ)
env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
arm = root / "knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/ArmVacuumDraft.lean"
sources = {p.stem: p for p in (arm, src / "PhaseFluxDraft.lean", src / "ReadScheduleDraft.lean",
                               src / "O6OpenVacuumDraft.lean", src / "O6TemperatureDraft.lean")}
additional = ("TransportVacuumDraft", "NativeSamplingMomentDraft", "NativeO6SeamResponseDraft",
              "NativeO6ConcurrentDraft", "loop/NativeClosedReturnDraft")
for module in additional:
    path = arm.parent / (module + ".lean")
    sources[path.stem] = path
sources["O6TwoGapReturnDraft"] = src / "O6TwoGapReturnDraft.lean"
groups = {"return": {Path(m).name for m in additional} | {"O6TwoGapReturnDraft"},
          "phase": {"PhaseFluxDraft", "ReadScheduleDraft"},
          "thermal": {"ArmVacuumDraft", "O6OpenVacuumDraft", "O6TemperatureDraft"}}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def run(argv, name):
    process = subprocess.run(argv, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / name).write_bytes(process.stdout)
    if process.returncode or re.search(rb"warning:|error:|sorryAx|Classical\.choice", process.stdout):
        raise RuntimeError((argv, process.returncode, process.stdout[-1000:]))
    return process.stdout

def imports(path):
    return re.findall(r"^(?:(?:public|private|meta) )?import\s+([^\s]+)", path.read_text(), re.M)

version = run(["lean", "--version"], "version.log").decode().strip()
assert "4.35.0" in version
roots = {root / lib.get("srcDir", ".") for lib in tomllib.loads((root / "lakefile.toml").read_text())["lean_lib"]}
closure = {}
def add(module):
    if module in closure or module in sources or module == "Init":
        return
    path = Path(*module.split(".")).with_suffix(".lean")
    matches = {r / path for r in roots if (r / path).is_file()}
    assert len(matches) == 1, (module, matches)
    p = next(iter(matches))
    assert "MATHLIB_BRIDGE" not in p.parts
    closure[module] = [p.relative_to(root).as_posix(), sha(p.read_bytes())]
    for name in imports(p):
        add(name)

data = {"lean": version, "modules": {}, "probes": {}}
for name, path in sources.items():
    text = path.read_text()
    assert not re.search(r"\b(?:sorry|admit|native_decide|classical|axiom|unsafe)\b|\bimport (?:Mathlib|Lean)\b", text)
    for dependency in imports(path):
        add(dependency)
    run(["lean", "-R", str(path.parent), "-o", str(out / (name + ".olean")), str(path)], name + ".build.log")
    record = run(["leanchecker", "-v", name], name + ".replay.log")
    assert ("replaying " + name).encode() in record
    data["modules"][name] = {
        "sha256": sha(path.read_bytes()),
        "theorems": len(re.findall(r"^(?:private )?theorem ", text, re.M)),
        "imports": imports(path),
        "replay": "PASS"
    }
    print(name, "PASS", flush=True)

manifest = (json.dumps(closure, sort_keys=True, indent=2) + "\n").encode()
(out / "closure.json").write_bytes(manifest)
data.update(native_sources=len(closure), closure_sha256=sha(manifest))
for group, expected in groups.items():
    check = (here / (group + ".lean.txt")).read_text()
    assert set(re.findall(r"^import (\w+)$", check, re.M)) == expected | {"Lean"}
    external = out / (group + ".lean")
    external.write_text(check)
    actual = run(["lean", str(external)], group + ".tsv")
    assert actual == (here / (group + ".tsv")).read_bytes(), group
    rows = actual.decode().splitlines()
    assert rows[-1] == "COUNT\t" + str(len(rows)-1)
    entries = [r.split("\t") for r in rows[:-1]]
    assert all(len(r) == 4 and r[3] in ("[]", "[propext]", "[Quot.sound]", "[propext, Quot.sound]", "[Quot.sound, propext]") for r in entries)
    assert len({r[1] for r in entries}) == len(entries)
    assert {r[0] for r in entries} == expected
    for name in expected:
        data["modules"][name]["declarations"] = Counter(r[3] for r in entries if r[0] == name)
    controls = run([sys.executable, "-B", str(here / (group + "_controls.py"))], group + ".log")
    data["probes"][group] = {"axioms_sha256": sha(actual), "controls": controls.decode().splitlines()}
    print(group, len(entries), "axiom rows matched", flush=True)
(out / "status.json").write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
print("PASS", len(closure), "native sources")
