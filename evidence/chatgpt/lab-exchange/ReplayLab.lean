import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Lab}] {}
  let base ← importModules #[{module := `AutoPhase}, {module := `Phase3_0186.GenesisDRPFixedLag}, {module := `Phase3_0185.GenesisDRPMetastability}, {module := `Phase3_0183.GenesisDRPTwoChannel}, {module := `Phase3_0184.GenesisDRPProtectedTrain}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for (n,c) in src.constants do
    if !base.contains n then cs := cs.insert n c
  if cs.isEmpty then throw (IO.userError "empty")
  let checked ← Lean.Kernel.Environment.replay cs base.toKernelEnv
  let runtime := [`CNNA.Lab.drift._unsafe_rec, `CNNA.Lab.sequenceOf._unsafe_rec,
    `CNNA.Lab.depth._unsafe_rec, `CNNA.Lab.uniform._unsafe_rec,
    `CNNA.Lab.pulses._unsafe_rec, `CNNA.Lab.run._unsafe_rec]
  let mut count := 0
  for (n,_) in cs do
    if (checked.find? n).isNone then
      unless runtime.contains n do throw (IO.userError s!"missing {n}")
      IO.println s!"Runtime helper outside replay {n}"
    else count := count + 1
  unless count == 263 && cs.size == 269 do throw (IO.userError "unexpected inventory")
  IO.println s!"Replayed {count} of {cs.size} declarations"
