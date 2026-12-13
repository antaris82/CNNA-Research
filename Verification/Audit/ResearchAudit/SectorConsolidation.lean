import Lean
import RESEARCH_R222_HISTORY_LORENTZ.R222_HistoricalLorentzBridge
import RESEARCH_R223_UNITARY_CONTEXT.R223_HermitianHistory
import RESEARCH_R223_UNITARY_CONTEXT.R223_HistoryOrientation
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229C_EigenspaceIff
import RESEARCH_R231_GLOBAL_COMPLEX_SPECTRUM.R231C_EigenLines
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepSpectrum
import RESEARCH_R237_GENESIS_DYNAMICS.R237_Translation
import RESEARCH_R237_GENESIS_DYNAMICS.R237_HeightResponse
import RESEARCH_R238_FORM_ORBIT.R238_HalfGeometry
import RESEARCH_R239_DIHEDRAL_FORMS.R239_HalfForm
import RESEARCH_R247_GLOBAL_ORDER.R247_SenaryOrder
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_Classification
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_SplitGeometry
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity

open Lean Elab Command
namespace ResearchAudit.SectorConsolidation

def expectedModules : List Name := [
  `RESEARCH_R222_HISTORY_LORENTZ.R222_HistoricalLorentzBridge,
  `RESEARCH_R223_UNITARY_CONTEXT.R223_HermitianHistory,
  `RESEARCH_R223_UNITARY_CONTEXT.R223_HistoryOrientation,
  `RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints,
  `RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity,
  `RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks,
  `RESEARCH_R228_P55_CLASSIFICATION.R228_P55Classification,
  `RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R253_CompressionScalarCertificates,
  `RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_SpectralProjectors,
  `RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank,
  `RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229C_EigenspaceIff,
  `RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport,
  `RESEARCH_R230_P55_COMMUTATOR.R230_RotationBridge,
  `RESEARCH_R230_P55_COMMUTATOR.R230C_KernelReduction,
  `RESEARCH_R224_P55_COMPLEX_SPECTRUM.R224_P55ComplexFrame,
  `RESEARCH_R225_P55_SPECTRAL_IDEMPOTENTS.R225_P55SpectralCoordinates,
  `RESEARCH_R226_P55_SPECTRAL_PROJECTORS.R226_P55SpectralProjectorLaws,
  `RESEARCH_R231_GLOBAL_COMPLEX_SPECTRUM.R231_GlobalComplexSpectrum,
  `RESEARCH_R231_GLOBAL_COMPLEX_SPECTRUM.R231C_EigenLines,
  `RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore,
  `RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepSpectrum,
  `RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic,
  `RESEARCH_R236_RESPONSE_ORBIT.R236_ResponseOrbit,
  `RESEARCH_R237_GENESIS_DYNAMICS.R237_DiscreteMotion,
  `RESEARCH_R237_GENESIS_DYNAMICS.R237_Translation,
  `RESEARCH_R237_GENESIS_DYNAMICS.R237_CrossedSectors,
  `RESEARCH_R237_GENESIS_DYNAMICS.R237_HeightResponse,
  `RESEARCH_R237_GENESIS_DYNAMICS.R237_SplitMotion,
  `RESEARCH_R237_GENESIS_DYNAMICS.R237_HalfStep,
  `RESEARCH_R238_FORM_ORBIT.R238_FormOrbit,
  `RESEARCH_R238_FORM_ORBIT.R238_HalfGeometry,
  `RESEARCH_R238_FORM_ORBIT.R238C_TernaryForm,
  `RESEARCH_R239_DIHEDRAL_FORMS.R239_ReflectionFamily,
  `RESEARCH_R239_DIHEDRAL_FORMS.R239_HalfForm,
  `RESEARCH_R239_DIHEDRAL_FORMS.R239C_ReflectionNotRotation,
  `RESEARCH_R240_ROTATION_ORDERS.R240_RotationOrders,
  `RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer,
  `RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs,
  `RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection,
  `RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge,
  `RESEARCH_R241_Q_STAGE_BRIDGE.R241C_QFormTail,
  `RESEARCH_R242_BINARY_RETURN.R242_AncestorInput,
  `RESEARCH_R242_BINARY_RETURN.R242_GaugeReturn,
  `RESEARCH_R242_BINARY_RETURN.R242_QLiftBridge,
  `RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles,
  `RESEARCH_R242_BINARY_RETURN.R242C_QLift,
  `RESEARCH_R243_CONCRETE_MODES.R243_ConcreteModes,
  `RESEARCH_R243_CONCRETE_MODES.R243C_ModeNoncommute,
  `RESEARCH_R244_BINARY_Q.R244_BinaryQ,
  `RESEARCH_R244_BINARY_Q.R244C_FamilyNull,
  `RESEARCH_R245_BINARY_Q_RANK.R245_BlockSpectrum,
  `RESEARCH_R245_BINARY_Q_RANK.R245_MiddleRank,
  `RESEARCH_R245_BINARY_Q_RANK.R245C_EndpointProjectors,
  `RESEARCH_R246_ANCESTOR_MATRIX.R246_AncestorMatrix,
  `RESEARCH_R246_ANCESTOR_MATRIX.R246C_AncestorInvariance,
  `RESEARCH_R247_GLOBAL_ORDER.R247_CompressionAlgebra,
  `RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder,
  `RESEARCH_R247_GLOBAL_ORDER.R247_SenaryOrder,
  `RESEARCH_R247_GLOBAL_ORDER.R247_AncestorKernel,
  `RESEARCH_R247_GLOBAL_ORDER.R247C_PathProjectors,
  `RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput,
  `RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation,
  `RESEARCH_R248_GENERAL_ARITY.R248_ProfileBridge,
  `RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift,
  `RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing,
  `RESEARCH_R249_GENERAL_BLOCKS.R249_BlockDensity,
  `RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix,
  `RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance,
  `RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum,
  `RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors,
  `RESEARCH_R250_PERIOD_CLASSIFICATION.R250_Bezout,
  `RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic,
  `RESEARCH_R250_PERIOD_CLASSIFICATION.R250_ExceptionArithmetic,
  `RESEARCH_R250_PERIOD_CLASSIFICATION.R250_QuarterResponse,
  `RESEARCH_R250_PERIOD_CLASSIFICATION.R250_Classification,
  `RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry,
  `RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods,
  `RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R253_TwoInvolutions,
  `RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251C_DihedralNormalForms,
  `RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,
  `RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_PathSupport,
  `RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport,
  `RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_SplitGeometry,
  `RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity
]

def allowedAxioms : List Name := [``propext, ``Quot.sound]

def usedConstants (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[])

def runFailClosed : CommandElabM Unit := do
  let env ← getEnv
  let modules := env.header.moduleNames.filter (fun m => expectedModules.contains m)
  let missing := expectedModules.filter (fun m => !modules.contains m)
  let unexpected := modules.filter (fun m => !expectedModules.contains m)
  let mut failures : Array MessageData := #[]
  if !missing.isEmpty then
    failures := failures.push m!"missing expected research modules: {missing}"
  if !unexpected.isEmpty then
    failures := failures.push m!"unexpected research modules not in manifest: {unexpected}"
  let mut inspected : Nat := 0
  let mut seen : List Name := []
  let mut axiomFree : Nat := 0
  let mut usesPropext : Nat := 0
  let mut usesQuotSound : Nat := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    if !(expectedModules.contains m) then continue
    inspected := inspected + 1
    if !seen.contains m then seen := m :: seen
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    if !bad.isEmpty then
      failures := failures.push m!"{n} (module {m}): forbidden axioms {bad}"
    if axs.isEmpty then axiomFree := axiomFree + 1
    if axs.contains ``propext then usesPropext := usesPropext + 1
    if axs.contains ``Quot.sound then usesQuotSound := usesQuotSound + 1
    match ci with
    | .axiomInfo _ => failures := failures.push m!"{n} (module {m}): axiom declaration"
    | .opaqueInfo _ => failures := failures.push m!"{n} (module {m}): opaque declaration"
    | _ => pure ()
    if ci.isUnsafe then
      failures := failures.push m!"{n} (module {m}): unsafe declaration"
    if (Compiler.implementedByAttr.getParam? env n).isSome then
      failures := failures.push m!"{n} (module {m}): @[implemented_by]"
    let cls := (usedConstants ci).filter (fun c => c.components.contains `Classical)
    if !cls.isEmpty then
      failures := failures.push m!"{n} (module {m}): direct Classical references {cls}"
  let empty := expectedModules.filter (fun m => !seen.contains m)
  if !empty.isEmpty then
    failures := failures.push m!"no constants for expected modules: {empty}"
  if inspected == 0 then
    failures := failures.push m!"no Research declarations inspected"
  if !failures.isEmpty then
    throwError (m!"R253 SECTOR FAIL-CLOSED: {failures.size} violation(s) across {modules.size} modules and {inspected} constants\n" ++
      MessageData.joinSep failures.toList "\n")
  logInfo m!"R253 SECTOR FAIL-CLOSED PASS: {modules.size} modules, {inspected} constants; \
    axiom-free {axiomFree}, propext {usesPropext}, Quot.sound {usesQuotSound}; \
    no other axioms, no unsafe/opaque/axiom declarations, no direct Classical references"

elab "#r253_sector_audit" : command => runFailClosed

end ResearchAudit.SectorConsolidation

set_option maxHeartbeats 0 in
#r253_sector_audit
