"""Reproduce the CL-179 kernel checks using the repository's native Lean environment."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
drafts = Path("knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN").resolve()
sources = [drafts / (name + ".lean") for name in (
    "ReferenceIncrementDraft", "ArmVacuumDraft", "TransportVacuumDraft",
    "NativeSamplingMomentDraft", "NativeO6SeamResponseDraft", "NativeO6ConcurrentDraft",
    "loop/NativeClosedReturnDraft")] + [here / "FiniteReferenceBudgetDraft.lean"]
bindings = "".join(hashlib.sha256(src.read_bytes()).hexdigest() + "  " + src.name + "\n"
                   for src in sources)
if bindings != (here / "dependencies.sha256").read_text():
    raise SystemExit("Draft source mismatch. Review the dependency change first.")
imports = set()
for src in sources:
    imports.update(re.findall(r"^import (\S+)", src.read_text(), re.M))
if sys.argv[1:] == ["--build-imports"]:
    native = imports - {src.stem for src in sources}
    subprocess.run(["lake", "build", *("+" + mod for mod in sorted(native))], check=True)
    sys.exit(0)
if sys.argv[1:]:
    raise SystemExit("Unknown option")
env = os.environ.copy()
with tempfile.TemporaryDirectory(prefix="finite-reference-") as work:
    env["LEAN_PATH"] = os.pathsep.join([work] + [str(Path(p).resolve()) for p in
                                     env["LEAN_PATH"].split(os.pathsep) if p])

    def check(cmd, record=None):
        p = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        if p.returncode or b"warning:" in p.stdout or b"error:" in p.stdout:
            sys.stderr.buffer.write(p.stdout)
            raise SystemExit("Compiler or checker diagnostic")
        if record and p.stdout != (here / record).read_bytes():
            raise SystemExit("Unexpected output for " + record)

    for src in sources:
        shutil.copyfile(src, Path(work) / src.name)
        check(["lean", "-j2", "-o", src.stem + ".olean", src.name])
        print("Compiled", src.stem, flush=True)
    check(["leanchecker", "-v", sources[-1].stem], "leanchecker.log")
    for test, record in [("Audit", "axioms.tsv"), ("Print", "endpoints.log")]:
        shutil.copyfile(here / (test + ".lean.txt"), Path(work) / (test + ".lean"))
        check(["lean", "-j2", test + ".lean"], record)
    print("Kernel replay and axiom inventories reproduced")
