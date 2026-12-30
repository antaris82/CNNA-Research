"""Verify the CL-397 rehearsal on a temporary Git index and optionally repeat the targeted Lean checks."""
from pathlib import Path
import argparse
import csv
import hashlib
import json
import os
import re
import subprocess as sp
import sys
import tempfile

if not __debug__:
    raise SystemExit("Use unoptimized Python.")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path)
parser.add_argument("--lib", type=Path, help="directory with the 1114 compiled dependencies to repeat the checks")
args = parser.parse_args()
root = args.checkout.resolve()
here = Path(__file__).resolve().parent
sys.path.insert(0, str(root / "knowledge"))
import config_migrations as cm

base = "40c2757fc3e921d40d0b840970ca758d86689f31"
trial = "85ab32ce34ef5ef37f654695ae7fc0d978214028"
digest = "21882653bac3125589f9ac85e7b2e8ba633586931b9171a3a9154be40fc2d0c1"
folder = root / "candidates/CL-397/3b4337bf8ec84cecb5ec2c1b6ad596d8"
sha = lambda b: hashlib.sha256(b).hexdigest()
raw = (folder / "MANIFEST.json").read_bytes()
assert sha(raw) == digest
manifest = json.loads(raw)
assert manifest['proof_authors'] == ['chatgpt']
for path, owner_sha in manifest["files"].items():
    assert sha((folder / path).read_bytes()) == owner_sha, path
mod = json.loads((folder / "summary.json").read_bytes())["module_names"]
assert len(mod) == len(set(mod)) == 25
prefix = "Phase3_0272.FTA."
layout = json.loads((here / "registered.json").read_bytes())
mods = [prefix + m for m in mod]
expected = {prefix + m: "PHASE_III/Phase3_0272/FTA/" + m + ".lean" for m in mod}
assert layout["modules"] == expected
assert sorted((here / "module-replay.log").read_text().splitlines()) == sorted("replaying " + m for m in mods)
for a, b in [("endpoint.log", "axioms.log"), ("test.log", "execute.log")]:
    assert (here / a).read_bytes() == (folder / b).read_bytes()
assert (here / "test.log").read_text().splitlines() == ["true"] * 9
assert len((here / "endpoint.log").read_text().splitlines()) == 343

with tempfile.TemporaryDirectory() as work:
    tmp = Path(work)
    env = dict(os.environ, GIT_INDEX_FILE=str(tmp / "index"))
    def git(*args):
        return sp.check_output(["git", *args], cwd=root, env=env)
    git("read-tree", base)
    git("apply", "--cached", "--whitespace=error", str(here / "qualified.patch"))
    assert git("write-tree").decode().strip() == trial
    registry = ["lakefile.toml", "tools/export/ExportDeps_All.lean"]
    assert set(git("diff", "--cached", "--name-only", base).decode().splitlines()) == set(registry + list(expected.values()))
    args4 = [git("show", tree + ":" + path).decode() for path in registry for tree in [base, trial]]
    previous, added = cm.check_shape(*args4)
    assert added == expected and len(previous) == 3427
    external = set()
    tree = tmp / "tree"
    def qualify(match):
        name = match.group(1)
        if name not in mod:
            external.add(name)
            return match.group(0)
        return "import " + prefix + name
    for m in mod:
        rel = expected[prefix + m]
        original = (folder / "lean" / (m + ".lean")).read_text()
        changed = re.sub(r'^import ([A-Za-z0-9._]+)$', qualify, original, flags=re.M)
        assert changed.encode() == git("show", trial + ":" + rel)
        assert changed.replace("import " + prefix, "import ") == original
        if args.lib:
            (tree / rel).parent.mkdir(exist_ok=True, parents=True)
            (tree / rel).write_bytes(changed.encode())
    assert sorted(external) == layout["retained"] and external.issubset(previous)
    print("Manifest, 25 module paths, 8 stock imports, configuration, unchanged proof bodies and stored results match.")
    if args.lib:
        (tmp / "sources.txt").write_text("\n".join(mods) + "\n")
        with (folder / "surface.tsv").open() as f:
            names = [row["name"] for row in csv.DictReader(f, delimiter="\t")]
        assert len(names) == len(set(names)) == 343
        (tmp / "EndpointProbe.lean").write_text("".join("import " + m + "\n" for m in mods)
                                                + "".join("#print axioms " + n + "\n" for n in names))
        (tmp / "Execute.lean").write_bytes((here / "Execute.lean.txt").read_bytes())
        sp.run(["bash", str(here / "commands.sh")], env=dict(os.environ, TREE=str(tree),
                LIB=str(args.lib.resolve()), CAND=str(folder)), check=True)
