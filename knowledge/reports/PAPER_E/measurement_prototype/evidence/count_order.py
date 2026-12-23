"""Run with the original 93 modules available on LEAN_PATH, e.g. after staging."""
from pathlib import Path
import subprocess as sp

names = Path(__file__).with_name('parent-order.txt').read_text().splitlines()
if len(names) != 93 or len(set(names)) != 93:
    raise SystemExit("Expected the 93 distinct original modules")
for label, order in [('parent', names), ('alphabetical', sorted(names))]:
    probe = 'import Lean\n'+''.join('import '+m+'\n' for m in order)
    probe += """open Lean Elab Command in
#eval show CommandElabM Unit from do
  let selected : Array Name := #[""" + ','.join('`'+m for m in names) + """]
  let e ← getEnv
  let mut total := 0
  let mut proofs := 0
  let mut generated := 0
  for (n, ci) in e.constants.map₁.toList do
    if let some idx := e.getModuleIdxFor? n then
      let md := e.header.moduleNames[idx.toNat]!
      if n == `CNNA.PaperFNativeBinary.threeQuarterQ.eq_1 ||
          n == `CNNA.PaperFNativeSampling.czero.eq_1 then
        generated := generated + 1
        IO.println s!"{n} -> {md}"
      if selected.contains md then
        total := total+1
        if ci matches .thmInfo _ then proofs := proofs+1
  unless generated == 2 do throwError "expected both generated equations"
  IO.println s!"declarations={total} theorem_constants={proofs}"
"""
    print(label,flush=True)
    sp.run(['lean','-j2','-DwarningAsError=true','--stdin'],input=probe,text=True,check=True)
