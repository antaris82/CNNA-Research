import Lean
import BridgeAE
import HaarSieveInterval
import HaarSieveProduct
import PaperA_Complements
import PaperA_D1
import PaperA_Handedness
import PaperA_Screen
import PaperA_Transport
import PaperA_TwoAngles
open Lean Elab Command
def anchors : List (Name × Nat × Nat) := [
(`BridgeAE,8,19),
(`HaarSieveInterval,394,405),
(`HaarSieveProduct,64,70),
(`HaarSieveProduct,85,95),
(`HaarSieveProduct,203,209),
(`HaarSieveProduct,256,265),
(`HaarSieveProduct,279,299),
(`PaperA_Complements,20,32),
(`PaperA_Complements,34,54),
(`PaperA_Complements,55,68),
(`PaperA_Complements,84,96),
(`PaperA_Complements,97,104),
(`PaperA_D1,10,31),
(`PaperA_D1,32,39),
(`PaperA_D1,40,48),
(`PaperA_D1,50,68),
(`PaperA_D1,69,80),
(`PaperA_Screen,18,33),
(`PaperA_Screen,34,39),
(`PaperA_Screen,41,45),
(`PaperA_Screen,47,55),
(`PaperA_TwoAngles,9,19),
(`PaperA_TwoAngles,32,41),
(`PaperA_TwoAngles,48,62),
(`PaperA_TwoAngles,63,69),
(`PaperA_Transport,17,19),
(`PaperA_Transport,21,28),
(`PaperA_Transport,30,41),
(`PaperA_Handedness,21,30),
(`PaperA_Handedness,32,39),
(`PaperA_Handedness,41,64),
(`PaperA_Handedness,66,73),
(`PaperA_Handedness,75,79),
(`PaperA_Handedness,85,93),
(`PaperA_Handedness,95,105),
(`PaperA_Handedness,107,130),
(`PaperA_Handedness,132,152),
(`PaperA_Handedness,156,175),
(`PaperA_Handedness,177,192),
(`PaperA_Handedness,194,203),
(`PaperA_Handedness,205,230),
(`PaperA_Handedness,232,243),
(`PaperA_Handedness,249,270)]
run_cmd do
  let env ← getEnv
  let mut tab : Std.HashMap Name (Array (Name × Nat × Nat)) := {}
  let want := anchors.map (·.1)
  for (n,_) in env.constants.map₁.toList do
    if n.isInternalDetail then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless want.contains m do continue
    let some d ← liftCoreM (findDeclarationRanges? n) | continue
    tab := tab.insert m ((tab.getD m #[]).push (n,d.range.pos.line,d.range.endPos.line))
  let mut all : NameSet := {}
  for (m,a,b) in anchors do
    let hs := (tab.getD m #[]).filter fun (_,x,y) => x ≤ b && a ≤ y
    if hs.isEmpty then throwError m!"EMPTY {m} {a} {b}"
    for (n,x,_) in hs do
      unless all.contains n do
        all := all.insert n
        let ax ← liftCoreM (collectAxioms n)
        for name in ax.toList do
          unless name == `propext || name == `Quot.sound do
            throwError "Unexpected axiom {name} for {n}"
        IO.println s!"{m}:{a}-{b} | {n} @{x} | {ax.toList}"
  IO.println s!"TOTAL {all.size}"
