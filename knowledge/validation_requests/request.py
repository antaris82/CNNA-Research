"""CL-104 independent targeted kernel replay; no review event or remote publication."""
from pathlib import Path
import collections
import hashlib
import json
import os
import re
import sqlite3
import subprocess
import tempfile

ROOT = Path.cwd()
BASE = "3ed5c56023c49e1063b9b8dbf8ae3d3c01a871a8"
CLAIM = "2eb3307c1aff44d09e56ac830512d75d"
DIGEST = "85a201441ff802429f47824341f69c8abf3424f9bb5a49ad654cd4b5c1f2b362"
CANDIDATE = ROOT / "candidates" / "CL-104" / CLAIM

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)

require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip() == BASE, "wrong base")
with sqlite3.connect(ROOT / "knowledge/RESEARCH.sqlite") as db:
    db.row_factory = sqlite3.Row
    row = db.execute("SELECT * FROM _review_changes WHERE id=?", ("CL-104",)).fetchone()
    require(row is not None and row["author"] == "claude" and row["status"] == "candidate_ready"
            and row["baseline_matches"] == 1 and row["candidate_digest"] == DIGEST,
            "wrong claim or stale candidate")
manifest = CANDIDATE / "MANIFEST.json"
require(sha(manifest) == DIGEST, "manifest mismatch")
m = json.loads(manifest.read_text())
require(m["claim_id"] == CLAIM and m["change_id"] == "CL-104", "claim identity mismatch")
for file, expected in m["files"].items():
    require(sha(CANDIDATE / file) == expected, "file digest mismatch: " + file)
require(len(m["files"]) == 9, "unexpected manifest file count")
print("CNNA_MANIFEST_OK CL-104", DIGEST, flush=True)

# The author already used Lean 4.35.0. Install the same pinned toolchain in
# this disposable runner via a SHA-256-verified Elan release asset.
with tempfile.TemporaryDirectory(prefix="cnna-cl104-") as directory:
    tmp = Path(directory)
    tar = tmp / "elan.tar.gz"
    run("curl", "--fail", "--location", "--silent", "--show-error", "--retry", "3",
        "--output", str(tar),
        "https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz")
    require(sha(tar) == "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4", "Elan asset digest mismatch")
    run("tar", "-xzf", str(tar), "-C", str(tmp))
    env = dict(os.environ, ELAN_HOME=str(tmp / "elan"))
    env["PATH"] = str(tmp / "elan" / "bin") + os.pathsep + env["PATH"]
    run(str(tmp / "elan-init"), "-y", "--default-toolchain", "none", "--no-modify-path", env=env)
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    require(toolchain == "leanprover/lean4:v4.35.0", "toolchain drift")
    run("elan", "toolchain", "install", toolchain, env=env)
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    require("4.35.0" in version and "eb6cafb" in version, "unexpected compiler")
    print(version, flush=True)
    run("lake", "build", "+Phase3_0200.FoilRegionalNative", "+Phase3_0191.GenesisFoilCellMixing",
        "+Phase3_0174.GenesisPairedLateralEntry", env=env)
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=ROOT, env=env, text=True).strip()
    # Resolve relative Lake paths from the repository root, not the scratch folder.
    paths = [str((ROOT / x).resolve()) for x in lean_path.split(os.pathsep) if x]
    probe_env = dict(env, LEAN_PATH=os.pathsep.join([str(tmp), *paths]))
    rows = {}
    pattern = r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$"
    def parse_axioms(output):
        result = {}
        for raw, ax in re.findall(pattern, output, re.M):
            private = raw.startswith("_private.")
            name = re.sub(r"^_private\.(?:Ax_)?CL104(?:TwoTick|Outlet)\.\d+\.", "", raw)
            require(name.startswith("LocalStar.Rootless.") and name not in result,
                    "unexpected or duplicate axiom name: " + raw)
            result[name] = (private, tuple(sorted(x.strip() for x in ax.split(",") if x.strip())))
        return result

    for filename, count in (("CL104TwoTick.lean", 28), ("CL104Outlet.lean", 106)):
        source = (CANDIDATE / filename).read_text()
        declarations = re.findall(r"^(private )?(?:noncomputable )?(?:theorem|def|abbrev|lemma|structure) ([A-Za-z0-9_']+)", source, re.M)
        endpoints = {"LocalStar.Rootless." + name: bool(private) for private, name in declarations}
        require(len(declarations) == len(endpoints) == count, "declaration count mismatch")
        probe = tmp / filename
        probe.write_text(source + "\n" + "\n".join("#print axioms " + n for n in endpoints) + "\n")
        proc = subprocess.run(["lean", "--root=" + str(tmp), "-o", str(probe.with_suffix(".olean")), str(probe)],
                              cwd=ROOT, env=probe_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(proc.stdout, flush=True)
        require(proc.returncode == 0, "Lean rejected " + filename)
        require(not re.search(r"declaration uses.*sorry|sorryAx|^.*?\b(?:error|warning):", proc.stdout, re.I | re.M),
                "unexpected Lean diagnostics")
        actual = parse_axioms(proc.stdout)
        require({name: private for name, (private, _) in actual.items()} == endpoints,
                "axiom endpoint/private classification mismatch")
        require(all(set(ax) <= {"propext", "Quot.sound"} for _, ax in actual.values()), "forbidden axiom")
        require(not (rows.keys() & actual.keys()), "duplicate across candidate modules")
        rows.update(actual)
    authored = parse_axioms((CANDIDATE / "axioms.log").read_text())
    require(rows == authored and len(rows) == 134, "independent axiom dump differs from sealed author log")
    print("CNNA_KERNEL_PASS CL-104", DIGEST, len(rows), dict(collections.Counter(",".join(x) for _, x in rows.values())), flush=True)
# No change event is emitted. The permanent request wrapper performs the final
# fail-closed catalogue checks. Integration and classical comparison are separate.
