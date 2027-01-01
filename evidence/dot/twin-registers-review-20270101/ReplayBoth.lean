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
            let allowed := [`CNNA.GroupingCheck.grouped._unsafe_rec, `CNNA.GroupingCheck.lagOut._unsafe_rec, `CNNA.GroupingCheck.lagIn._unsafe_rec, `CNNA.GroupingCheck.tail._unsafe_rec, `CNNA.GroupingCheck.flat._unsafe_rec, `CNNA.GroupingCheck.size._unsafe_rec, `CNNA.GroupingCheck.stored._unsafe_rec, `CNNA.Twin.run._unsafe_rec]
            unless allowed.contains n && (match c with | .defnInfo d => d.safety == .partial | _ => false) do throw (IO.userError s!"missing {n}")
            IO.println s!"excluded partial compiler helper {n}"
        else count := count + 1
    IO.println s!"{target} replayed {count}/{cs.size}"
def main : IO Unit := do
    initSearchPath (← findSysroot)
    check `GroupingCheck #[{module := `Phase}]
    check `Twin #[{module := `GroupingCheck}]
