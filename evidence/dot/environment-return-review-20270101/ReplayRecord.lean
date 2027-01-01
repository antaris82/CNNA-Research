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
    for (n,c) in cs do
        if (checked.find? n).isNone then
            let allowed := ([] : List Name)
            unless allowed.contains n && (match c with | .defnInfo d => d.safety == .partial | _ => false) do throw (IO.userError s!"missing {n}")
            IO.println s!"excluded partial compiler helper {n}"
        else count := count + 1
    IO.println s!"{target} replayed {count}/{cs.size}"
def main : IO Unit := do
    initSearchPath (← findSysroot)
    check `RecordCheck #[{module := `Twin},{module := `Phase3_0189.GenesisDRPExclusiveRecord},{module := `Phase3_0269.RealProtectedDecision}]
