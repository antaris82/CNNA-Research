import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `AutoPhase}] {}
  let base ← importModules #[{module := `Phase3_0212.CL104Outlet}, {module := `Phase3_0184.GenesisDRPProtectedBridge}, {module := `Phase3_0185.GenesisDRPReservoirPhase}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for (n,c) in src.constants do
    if !base.contains n then cs := cs.insert n c
  if cs.isEmpty then throw (IO.userError "empty")
  let checked ← Lean.Kernel.Environment.replay cs base.toKernelEnv
  for (n,_) in cs do
    if (checked.find? n).isNone then throw (IO.userError s!"missing {n}")
  IO.println s!"Replayed {cs.size} declarations"
