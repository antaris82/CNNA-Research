import Lean
open Lean
def check (target : Name) (deps : Array Import) : IO Unit := do
    let src ← importModules #[{module := target}] {}
    let base ← importModules deps {}
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for (n,c) in src.constants do
        if !base.contains n then cs := cs.insert n c
    if cs.isEmpty then throw (IO.userError "empty")
    let checked ← Lean.Kernel.Environment.replay cs base.toKernelEnv
    let mut count := 0
    for (n,_c) in cs do
        if (checked.find? n).isNone then
            throw (IO.userError s!"missing {n}")
        else count := count + 1
    IO.println s!"{target} replayed {count}/{cs.size}"
def main : IO Unit := do
    initSearchPath (← findSysroot)
    check `Outlet #[{module := `DrainCheck},{module := `RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic}]
