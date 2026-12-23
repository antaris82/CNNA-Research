"""Rebuild the study from the named source files. No output is written to the source tree."""
from pathlib import Path
import argparse
from hashlib import sha256
import os
import re
import subprocess as sp
import tempfile
from graphlib import TopologicalSorter

here = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--root", type=Path, default=here.parents[3], help="CNNA checkout root")
cli.add_argument("--reuse-studies", action="store_true", help="use prebuilt study dependencies on LEAN_PATH")
cli.add_argument("--logs", type=Path, help="empty or new output directory")
args = cli.parse_args()
root = args.root.resolve()
if args.logs:
    args.logs.mkdir(parents=True, exist_ok=True)
    if any(args.logs.iterdir()):
        raise SystemExit("use an empty directory for logs")

def report(log, text):
    if args.logs:
        (args.logs / log).write_text(text)
    print(text, end="", flush=True)

def run(cmd, **kwargs):
    r = sp.run(cmd, text=True, stdout=sp.PIPE, stderr=sp.STDOUT, **kwargs)
    if r.returncode:
        raise SystemExit(f"{cmd} exited {r.returncode}\n{r.stdout}")
    return r.stdout

version = run(["lean","--version"])
if "version 4.35.0," not in version:
    raise SystemExit(version)
report("toolchain.log", version)

def checked(group):
    result = {}
    for line in (here / "evidence" / (group + ".tsv")).read_text().splitlines():
        name, digest, path = line.split("\t")
        p = root / path
        if name in result or sha256(p.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Duplicate module or source mismatch for {p}")
        result[name] = p
    return result

products, parents = checked("products"), checked("studies")
modules = {p.stem:p for folder in ("formal","coding","carry","angle","lorentz","static","space","front","train","serial")
           for p in sorted((here / folder).glob("*.lean"))}
if set(modules).intersection(parents) or not {"LagLimits","LagFrame","CosSeparation","ScreenMeter","StaticPreload","OpticalMeter","UniformSign","Ranging","FrontAttenuation","TrainLag","SerialLocal","SerialExtension"} <= modules.keys():
    raise SystemExit("Unexpected study layout")
if parents["JointStep"].read_bytes() != products["Phase3_0261.CL288JointStep"].read_bytes():
    raise SystemExit("Resolve JointStep collision explicitly before continuing.")
print("sources",len(products),"project,",len(parents),"upstream studies,",len(modules),"new")
needed = set(modules)
graph = {}
for k,p in {**parents,**modules}.items():
    deps = re.findall(r"^(?:(?:public|private) )?import\s+([\w.]+)",p.read_text(),re.M)
    for dep in deps:
        if dep not in products and dep not in modules and dep not in parents and dep not in {"Init","Lean","Std"}:
            raise SystemExit("Unknown dependency: "+dep)
    graph[k] = [d for d in deps if d in parents or d in modules]
order = list(TopologicalSorter(graph).static_order())
order = [m for m in order if m in needed or not args.reuse_studies]

def probe(names):
    return "import Lean\n" + "".join("import "+m+"\n" for m in names) + """
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let selected : Array Name := #[""" + ",".join("`"+m for m in names) + """]
  let e ← getEnv
  let mut found : Std.HashSet Name := {}
  let mut total := 0
  let mut proofs := 0
  let mut ax : Std.HashMap Name Nat := {}
  for (n, ci) in e.constants.map₁.toList do
    if let some idx := e.getModuleIdxFor? n then
      let md := e.header.moduleNames[idx.toNat]!
      if selected.contains md then
        found := found.insert md
        total := total + 1
        if ci matches .thmInfo _ then proofs := proofs + 1
        for a in ← Lean.collectAxioms n do
          unless a == `propext || a == `Quot.sound do
            throwError "disallowed axiom {a} at {n}"
          ax := ax.insert a (ax.getD a 0 + 1)
  for m in selected do
    unless found.contains m do throwError "empty or absent module {m}"
  IO.println s!"modules={found.size} declarations={total} theorem_constants={proofs}"
  for (a,c) in ax.toList do IO.println s!"{a}: {c}"
#print axioms CNNA.PaperELag.theorem_eight
#print axioms CNNA.PaperELag.finite_realization
#print axioms CNNA.PaperELag.aperiodic
#print axioms CNNA.PaperELag.recorded_in_every_frame
#print axioms CNNA.PaperELag.frame_cubic
#print axioms CNNA.PaperELag.independent_separation
#print axioms CNNA.PaperEAngle.unique
#print axioms CNNA.PaperETrain.total
#print axioms CNNA.PaperETrain.first_contact
#print axioms CNNA.PaperETrain.block_index
#print axioms CNNA.PaperETrain.limit_at_stations
#print axioms CNNA.PaperETrain.finite_at_stations
#print axioms CNNA.PaperEFront.distance_exists
#print axioms CNNA.PaperEFront.both_below
#print axioms CNNA.PaperEFront.trapped_exists
#print axioms CNNA.PaperESpace.reference_run
#print axioms CNNA.PaperESpace.uniform_iff
#print axioms CNNA.PaperESpace.calibrated_test
#print axioms CNNA.PaperESpace.decoded
#print axioms CNNA.PaperESpace.stationary
#print axioms CNNA.PaperESpace.flight
#print axioms CNNA.PaperESpace.shorter
#print axioms CNNA.PaperESpace.same_dynamics
#print axioms CNNA.PaperESpace.feasible
#print axioms CNNA.PaperESpace.site_line
#print axioms CNNA.PaperESpace.uncorrected
#print axioms CNNA.PaperESerial.local_word
#print axioms CNNA.PaperESerial.recorded
"""

with tempfile.TemporaryDirectory(prefix="paper-e-") as work:
    wd = Path(work)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(wd)] + [str(Path(p).resolve()) for p in
                                     os.environ.get("LEAN_PATH","").split(os.pathsep) if p])
    log = []
    for m in order:
        source = (modules[m] if m in modules else parents[m]).read_bytes()
        if m == "JointStep":
            source = b"import Phase3_0261.CL288JointStep\n"
        (wd/(m+".lean")).write_bytes(source)
        output = run(["lean","-j2","-DwarningAsError=true","-o",m+".olean",m+".lean"],cwd=wd,env=env)
        if output.strip():
            raise SystemExit(f"{m}: unexpected compiler output\n{output}")
        log.append(m+" OK\n")
        print(m,flush=True)
    report("build.log","".join(line for line in log if line.split()[0] in needed))
    names = [m for m in order if m in needed]
    report("axioms.log",run(["lean","-j2","-DwarningAsError=true","--stdin"],
                           input=probe(names),cwd=wd,env=env))
    kernel = run(["leanchecker","--verbose",*names],env=env,cwd=wd)
    for m in names:
        if ("replaying "+m) not in kernel.splitlines():
            raise SystemExit("Missing kernel replay: "+m+"\n"+kernel)
    report("kernel.log",kernel)
