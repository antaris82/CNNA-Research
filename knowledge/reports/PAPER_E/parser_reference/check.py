"""Run with the Lean 4.35.0 study and production dependency directories on LEAN_PATH."""
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile

here = Path(__file__).resolve().parent
proof = here.parent / "measurement_prototype" / "execproof"
drivers = proof / "io"
case_test = r"""
import NativeDecimal
open NativeDecimal

private def strings : Nat → List String
  | 0 => [""]
  | n+1 => (strings n).flatMap (fun x => ["0", "9", "2", "_", "a", "+", "٤", " "].map (x ++ ·))

#eval show IO Unit from do
  let mut count := 0
  for n in List.range 6 do
    for s in strings n do
      if decimalUtf8? s != s.toNat? then throw <| IO.userError s!"Mismatch {s}"
      count := count + 1
  let rows : List (String × Option Nat) := [
    ("0", some 0), ("01_234", some 1234), ("_4", none), ("4_", none), ("4__5", none),
    ("00000", some 0), ("1234567890123456789012345", some 1234567890123456789012345),
    ("４", none), ("𝟜", none), ("١", none), ("12\n", none), ("1_２", none)]
  for (s, want) in rows do
    if decimalUtf8? s != want || s.toNat? != want then throw <| IO.userError s!"Mismatch {s}"
  IO.println s!"PASS {count} exhaustive cases and {rows.length} expected results"
"""
audit = r"""
import Lean
import MODULENAME
open Lean Elab Command
set_option maxHeartbeats 0 in
#eval show CommandElabM Unit from do
  let e ← getEnv
  let mut total := 0
  let mut special := 0
  for (n, _) in e.constants.map₁.toList do
    if let some idx := e.getModuleIdxFor? n then
      if e.header.moduleNames[idx.toNat]! == `MODULENAME then
        total := total+1
        for a in ← Lean.collectAxioms n do
          unless a == `propext || a == `Quot.sound do
            if `MODULENAME == `CompareDecimal && a == `Classical.choice then
              special := special+1
            else
              throwError "disallowed axiom {a} at {n}"
  if total == 0 then throwError "empty module"
  if `MODULENAME == `CompareDecimal && special == 0 then throwError "unexpected reference profile"
  IO.println s!"MODULENAME {total} constants, {special} depending on Classical.choice"
"""
checks = {
    "NativeDecimal": ["NativeDecimal.decimalUtf8?"],
    "DriverArguments": ["NativeDecimal.demoBlocks", "NativeDecimal.gainPair"],
    "DecimalSpec": ["NativeDecimal.ofList_spec", "NativeDecimal.native_spec", "NativeDecimal.demo_spec", "NativeDecimal.gain_spec"],
    "Demo": ["main"],
    "Gain": ["main"],
    "CompareDecimal": ["String.toNat?", "NativeDecimal.decimalUtf8_eq", "NativeDecimal.demo_eq", "NativeDecimal.gain_eq"]
}

def run(*args, stdin=None, ok=True):
    p = sp.run(args, cwd=wd, env=env, input=stdin, text=True, capture_output=True)
    if (p.returncode == 0) != ok:
        raise RuntimeError(f"{args} {p.stdout} {p.stderr}")
    if not ok and "Usage:" not in p.stderr + p.stdout:
        raise RuntimeError("expected a usage error")
    return p.stdout

with tempfile.TemporaryDirectory() as work:
    wd = Path(work)
    env = dict(os.environ, LEAN_PATH=work+os.pathsep+os.environ["LEAN_PATH"])
    version = run("lean", "--version")
    if "version 4.35.0," not in version:
        raise SystemExit(version)
    print(version.strip())
    lean = ["lean", "-j1", "-DwarningAsError=true"]
    for name, targets in checks.items():
        src = name + ".lean"
        folder = here if name == "CompareDecimal" else drivers if name in ("Demo","Gain") else proof
        shutil.copyfile(folder/src, wd/src)
        run(*lean, "-o", name+".olean", src)
        output = run("leanchecker", "--verbose", name)
        if output.strip() != "replaying "+name:
            raise RuntimeError(output)
        print(output.strip())
        code = audit.replace("MODULENAME",name)+"".join("#print axioms "+t+"\n" for t in targets)
        print(run(*lean, "--stdin", stdin=code).strip(), flush=True)
    print(run(*lean, "--stdin", stdin=case_test).strip())
    def execute(driver, *args, ok=True):
        return run(*lean, "--run", driver+".lean", *args, ok=ok)
    for args in [(),("21",),("0_2_1",)]:
        if execute("Demo", *args) != (drivers/"sample.csv").read_text():
            raise RuntimeError("trace mismatch")
    (wd/"extended.csv").write_text(execute("Demo", "64"))
    for csv in [drivers/"sample.csv", wd/"extended.csv"]:
        print(run("python3", str(drivers/"check_contacts.py"), str(csv)).strip())
    for args, result in [((),(20,203,"true")), (("20","202"),(20,202,"false")),
                         (("2_0","2_03"),(20,203,"true")), (("0","8"),(0,8,"false")),
                         (("0","9"),(0,9,"true"))]:
        n, g, flag = result
        if execute("Gain", *args) != f"last_block={n} normalized_gain={g} spaced={flag}\n":
            raise RuntimeError("gain mismatch")
    for args in [["0"], ["1__0"], ["_2"], ["１"], ["1","2"]]:
        execute("Demo", *args, ok=False)
    for args in [["20"], ["1_","2"], ["2","1__2"], ["0","8","9"], ["٢","09"]]:
        execute("Gain", *args, ok=False)
    print("PASS 19 driver calls including 10 expected usage errors")
