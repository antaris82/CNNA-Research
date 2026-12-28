import Lean
import LocalStar.ResponseLorentzB13BasisNondegenerate
import LocalStar.ResponseLorentzB13Carrier
import LocalStar.ResponseLorentzB13GramMatrix
import LocalStar.ResponseLorentzB13SignAmbiguity
import LocalStar.ResponseLorentzB13SpanReconstruction
import LocalStar.ResponseLorentzB13SpectralCarrier
import LocalStar.ResponseLorentzFormSpec
import LocalStar.ResponseLorentzUniqueness
import Phase3_0001.Reduction
import Phase3_0091.SpectralTrace
import Phase3_0100.GlobalCommutant
import Phase3_0148.GenesisResponseOrder
import Phase3_0163.ComplementInteraction
import Phase3_0251.CR270e0dabHaarScreen
import Phase3_0251.CR270e0dabNullScreen
import Phase3_0254.CR53d36368BankEigen
import Phase3_0254.CR53d36368TimeDensity
import RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251C_DihedralNormalForms
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity
import Rootless_Global.G426TrackedCylinderTrace
import Rootless_Global.G708HaarAlgebraComplexClassification
open Lean Elab Command
def anchors : List (Name × Nat × Nat) := [
(`LocalStar.ResponseLorentzB13BasisNondegenerate,71,79),
(`LocalStar.ResponseLorentzB13Carrier,24,31),
(`LocalStar.ResponseLorentzB13GramMatrix,33,49),
(`LocalStar.ResponseLorentzB13SignAmbiguity,12,29),
(`LocalStar.ResponseLorentzB13SpanReconstruction,163,180),
(`LocalStar.ResponseLorentzB13SpectralCarrier,37,68),
(`LocalStar.ResponseLorentzFormSpec,29,51),
(`LocalStar.ResponseLorentzUniqueness,73,81),
(`LocalStar.ResponseLorentzUniqueness,125,135),
(`Phase3_0001.Reduction,93,102),
(`Phase3_0001.Reduction,106,131),
(`Phase3_0091.SpectralTrace,125,157),
(`Phase3_0100.GlobalCommutant,50,82),
(`Phase3_0100.GlobalCommutant,87,117),
(`Phase3_0100.GlobalCommutant,134,147),
(`Phase3_0148.GenesisResponseOrder,17,46),
(`Phase3_0148.GenesisResponseOrder,72,92),
(`Phase3_0148.GenesisResponseOrder,111,161),
(`Phase3_0163.ComplementInteraction,156,181),
(`Phase3_0251.CR270e0dabHaarScreen,86,98),
(`Phase3_0251.CR270e0dabHaarScreen,167,169),
(`Phase3_0251.CR270e0dabHaarScreen,199,218),
(`Phase3_0251.CR270e0dabNullScreen,64,69),
(`Phase3_0251.CR270e0dabNullScreen,76,103),
(`Phase3_0254.CR53d36368BankEigen,148,178),
(`Phase3_0254.CR53d36368TimeDensity,144,167),
(`RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift,1357,1364),
(`RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput,17,28),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251C_DihedralNormalForms,257,277),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods,166,213),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity,313,341),
(`Rootless_Global.G426TrackedCylinderTrace,102,111),
(`Rootless_Global.G708HaarAlgebraComplexClassification,12,41),
(`Rootless_Global.G708HaarAlgebraComplexClassification,65,83)]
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
