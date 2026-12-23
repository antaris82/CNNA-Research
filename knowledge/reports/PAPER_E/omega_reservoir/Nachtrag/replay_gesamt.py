from pathlib import Path
from hashlib import sha256
from graphlib import TopologicalSorter
import os
import re
import subprocess
import sys
import tempfile

tools_dir = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve(strict=True) if len(sys.argv)>1 else tools_dir.parents[4]
base = repo / 'knowledge/reports/PAPER_E/omega_reservoir'
extra = base / 'Nachtrag'
src = repo / 'knowledge/reports/PAPER_H'
new = {p.stem: p for p in sorted(base.glob('*.lean'))}
supplement = {p.stem:p for p in sorted(extra.glob('*.lean'))}
if set(supplement) != {'LiveStability','ReleaseGain','BankLeakage','RelativeInput'}:
    sys.exit('Incomplete supplement')
new.update(supplement)
upstream = {m: src / 'relational_motion/src' / (m + '.lean') for m in
            ('SixArm', 'JointStep', 'TreeCellCoordinates', 'OmegaCellTreeN')}
upstream['ContactTreeN'] = src / 'terminal_energy/ContactTreeN.lean'
if upstream['JointStep'].read_bytes() != (repo / 'PHASE_III/Phase3_0261/CL288JointStep.lean').read_bytes():
    sys.exit('JointStep changed. Resolve the module alias before replay.')
all_files = upstream | new
expected = {}
for row in (tools_dir/'LEAN_INPUTS.sha256').read_text().splitlines():
    digest, filename = row.split('  ',1)
    if filename in expected:
        sys.exit('Duplicate source in manifest')
    expected[filename] = digest
observed = {p.relative_to(repo).as_posix(): sha256(p.read_bytes()).hexdigest() for p in all_files.values()}
if observed != expected:
    sys.exit('Study or upstream sources differ from the 45 frozen inputs')
print('Source hashes verified',len(observed),flush=True)
graph, roots = {}, set()
for m, p in all_files.items():
    text = p.read_text()
    deps = re.findall(r'^(?:(?:public|private) )?import\s+([\w.]+)', text, re.M)
    graph[m] = [d for d in deps if d in all_files]
    roots.update(d for d in deps if d not in all_files)
    if m in new and re.search(r'\b(sorry|admit|axiom|native_decide|Classical|classical|Mathlib|unsafe|simpa)\b|\bsimp\s+\[', text):
        sys.exit('Unexpected proof dependency or tactic in ' + m)
order = list(TopologicalSorter(graph).static_order())
if len(new) != 40 or not {'LiveLedger','IsometricLimit', 'SparseWorld', 'SecondMoment', 'TailCoherence', 'PortAfterglow', 'ClockSquare'} <= new.keys():
    sys.exit('Incomplete study')
print('study modules',len(new),'support modules',len(upstream),'direct project imports',len(roots),flush=True)
env = dict(os.environ)
env.pop('LEAN_PATH',None)
env.setdefault('LEAN_NUM_THREADS','4')

def run(*cmd, cwd=repo):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit('Failed ' + ' '.join(map(str,cmd)))
    return proc.stdout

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
"""

print(run('lean','--version').strip(),flush=True)
build = run('lake','build',*sorted(roots))
print(build.strip().splitlines()[-1],flush=True)
print('targeted roots:',*sorted(roots),flush=True)
with tempfile.TemporaryDirectory(prefix='cnna-reservoir-') as td:
    tmp = Path(td)
    env['LEAN_PATH'] = os.pathsep.join([td,str(repo / '.lake/build/lib/lean')])
    for m in order:
        path = all_files[m]
        out = run('lean','-DwarningAsError=true','-j2','-o',tmp / (m+'.olean'),path.name,cwd=path.parent)
        if out.strip():
            print(out)
        print('built',m,flush=True)
    for i in range(0,len(order),7):
        group = order[i:i+7]
        out = run('leanchecker','--verbose',*group,cwd=tmp)
        seen = re.findall(r'^replaying (\S+)$',out,re.M)
        if sorted(seen) != sorted(group):
            sys.exit('Unexpected replay output '+out)
        print('kernel replay',*seen,flush=True)
    for collection in (upstream,new,supplement):
        audit = probe(list(collection))
        if collection is new:
            for name in ('Radiative.relative_stability','Radiative.uniform_quiet','SignedBranches.all_children','SignedBranches.height_child','FullReturn.net_limit','FullReturn.dark_stock_later',
                         'IsometricLimit.dark','IsometricLimit.all_future',
                         'PortDischarge.binary','PortAfterglow.cumulative_limit',
                         'TailLedger.optimal_excess','TailCoherence.recovered_cross_term',
                         'LoadedContact.not_isometric','SlowTrigger.weak_both',
                         'InfiniteBlocks.one_world','Sparse.fixed_finite_moment',
                         'SecondMoment.complete_exact','UniformMeter.uniform_stability','ClockSquare.operator_divergence','Radiative.autonomous_release','Radiative.all_inputs','Radiative.permanent'):
                audit += '#print axioms CNNA.' + name + '\n'
        (tmp/'Audit.lean').write_text(audit)
        print(run('lean','-DwarningAsError=true','Audit.lean',cwd=tmp).strip(),flush=True)
print(run(sys.executable,'-B',tools_dir.parent/'checks.py',cwd=tools_dir.parent).strip())
print(run(sys.executable,'-B',tools_dir/'kontrolle.py',cwd=tools_dir).strip())
print('PASS targeted study replay, no whole-project gate or paper release')
