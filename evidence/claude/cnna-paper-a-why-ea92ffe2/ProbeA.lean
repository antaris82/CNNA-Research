import Lean
import ConsolidatedR51.PinnedCompletenessNecessary
import ConsolidatedR53.PinnedCompletionExactStrength
import ConsolidatedR67.HaarCompletenessSandwich
import LocalStar.BarycentricChoiceRetract
import LocalStar.ResponseFullLieClassification
import LocalStar.ResponseLorentzB13BasisNondegenerate
import LocalStar.ResponseLorentzB13Carrier
import LocalStar.ResponseLorentzB13Core
import LocalStar.ResponseLorentzB13GramMatrix
import LocalStar.ResponseLorentzB13SignAmbiguity
import LocalStar.ResponseLorentzB13SpanReconstruction
import LocalStar.ResponseLorentzB13SpectralCarrier
import LocalStar.ResponseLorentzDefect
import LocalStar.ResponseLorentzDiagonalSymmetry
import LocalStar.ResponseLorentzFormSpec
import LocalStar.ResponseLorentzUniqueness
import LocalStar.ResponsePLieClassification
import LocalStar.TreeDirichlet
import LocalStar.ZornInformation
import Phase3_0001.Reduction
import Phase3_0002.Arity
import Phase3_0002.ArityChain
import Phase3_0006.ChainHilbert
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Phase3_0009.ComplexModule
import Phase3_0010.PresentedClosure
import Phase3_0011.ResponseComplexClosure
import Phase3_0013.OrderedPair
import Phase3_0015.PairQuadraticScore
import Phase3_0019.ParityObstruction
import Phase3_0020.CofinalOptimality
import Phase3_0022.SignActions
import Phase3_0024.SignCompleteness
import Phase3_0045.ProjectiveOrientation
import Phase3_0054.GlobalProjectorMap
import Phase3_0091.SpectralTrace
import Phase3_0092.WaveCore
import Phase3_0100.GlobalCommutant
import Phase3_0125.QuaternionFixture
import Phase3_0137.ZornQuaternion
import Phase3_0148.GenesisEdgePreparation
import Phase3_0148.GenesisResponseOrder
import Phase3_0148.ResponseComplementNet
import Phase3_0163.ComplementInteraction
import Phase3_0180.GenesisResponseComplementAtlas
import Phase3_0181.GenesisComplementReconstruction
import Phase3_0190.GenesisFoilSelectionNoGo
import Phase3_0197.R221SignedSplitP55Plane
import Phase3_0201.FoilO6TaperedWindow
import Phase3_0244.CL205GCount
import Phase3_0244.CL205GFiniteResponse
import Phase3_0244.CL205GGlobalClock
import Phase3_0244.CL205GO6Core
import Phase3_0250.CL160ArmVacuum
import Phase3_0250.CL160NativeO6Concurrent
import Phase3_0250.CL160NativeSamplingMoment
import Phase3_0251.CR270e0dabHaarFlight
import Phase3_0251.CR270e0dabHaarScreen
import Phase3_0251.CR270e0dabNullScreen
import Phase3_0251.CR270e0dabPairedRadiation
import Phase3_0252.CRbb48f6c0LoopCharacters
import Phase3_0253.CR5901637bMemoryGeometry
import Phase3_0253.CR5901637bMemoryLaw
import Phase3_0254.CR53d36368BankEigen
import Phase3_0254.CR53d36368HelicityTest
import Phase3_0254.CR53d36368OrbitPoisson
import Phase3_0254.CR53d36368PhasePackets
import Phase3_0254.CR53d36368TimeDensity
import Phase3_0255.CR20b40093BlindCircular
import Phase3_0255.CR20b40093RealAnalyzer
import Phase3_0261.CL288NativeBinaryPhaseCounter
import Phase3_0263.FixedCarrierClock
import Phase3_0263.FixedCarrierClockLimit
import Phase3_0263.FixedChordLimit
import Phase3_0263.FixedChordWeak
import Phase3_0263.NativePhaseLimit
import PrimitiveTree.UnaryPaths
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer
import RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockDensity
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_ExceptionArithmetic
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_QuarterResponse
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251C_DihedralNormalForms
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_PathSupport
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
import Rootless_Ends.H0CommonPast
import Rootless_Ends.H1e7eDirectionalEndInjection
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G0aFiniteFluxGate
import Rootless_Global.G0bEnergyDomain
import Rootless_Global.G0cFiniteResponseCharts
import Rootless_Global.G0dPrimitiveTranslation
import Rootless_Global.G0j12IntrinsicFiniteTerminals
import Rootless_Global.G0j13IntrinsicEnergyResponse
import Rootless_Global.G0j19IntrinsicDtNEntries
import Rootless_Global.G0j20IntrinsicDtNMatrixAction
import Rootless_Global.G0j21IntrinsicTerminalElimination
import Rootless_Global.G0j22IntrinsicSchurRefinement
import Rootless_Global.G0j25NestedExteriorBackreaction
import Rootless_Global.G0j28ExactPrimitiveEnergy
import Rootless_Global.G0j29GlobalExactEnergyGap
import Rootless_Global.G0j30EnergyCauchyCriterion
import Rootless_Global.G0j36ConstructiveLimitPotential
import Rootless_Global.G0kFiniteOmegaSlices
import Rootless_Global.G0tPrimitiveEdgeCut
import Rootless_Global.G0uPrimitiveResponse
import Rootless_Global.G102AdjacentStarOverlap
import Rootless_Global.G141OmegaHistoricalDualSchurGate
import Rootless_Global.G143OmegaFourChartZornGate
import Rootless_Global.G172ConstructiveFiniteOmegaSolver
import Rootless_Global.G173ExecutableFiniteDtN
import Rootless_Global.G17SiblingFreeResponse
import Rootless_Global.G192FiniteGradientChainStabilization
import Rootless_Global.G200GreenThreePoint
import Rootless_Global.G201CofinalTraceCompletion
import Rootless_Global.G202ManyRegionGluing
import Rootless_Global.G209CofinalExactEnergy
import Rootless_Global.G20SiblingKirchhoff
import Rootless_Global.G221CofinalFirstHitInterface
import Rootless_Global.G222CofinalFirstHitEncoding
import Rootless_Global.G223ExplicitCofinalSchedule
import Rootless_Global.G230CofiniteSiblingPinning
import Rootless_Global.G233CofiniteSiblingEnergy
import Rootless_Global.G235FullLayerNonuniqueExtension
import Rootless_Global.G240FiniteTraceCofiniteLimit
import Rootless_Global.G249ResponseClockVersusHeight
import Rootless_Global.G257FiniteEnergyPointVariation
import Rootless_Global.G25SiblingIntrinsicLeafOperator
import Rootless_Global.G282OneEdgeRealEmbedding
import Rootless_Global.G284IrrationalEnergyElement
import Rootless_Global.G370SectorCylinderCauchy
import Rootless_Global.G376CylinderHaarRefinement
import Rootless_Global.G398LevelHaarForm
import Rootless_Global.G40ConfluentTwoTerminalFreeResponse
import Rootless_Global.G426TrackedCylinderTrace
import Rootless_Global.G444HaarBoundarySpectralEnergy
import Rootless_Global.G451HaarBlockDtNBridge
import Rootless_Global.G45ComputedConfluentGeodesic
import Rootless_Global.G465StrictHaarOperatorDomain
import Rootless_Global.G472StrictHaarFormDomain
import Rootless_Global.G478HaarRealLiftExactEnergy
import Rootless_Global.G526HaarDirectedStages
import Rootless_Global.G531HaarUnionNonDensity
import Rootless_Global.G537HaarAnchoredStageOrder
import Rootless_Global.G53PrimitiveFiniteHullVariationalEquivalence
import Rootless_Global.G542HaarGlobalNamedEnergyLimit
import Rootless_Global.G546HaarTrackedEnergyCompletion
import Rootless_Global.G548HaarCompletionDiagonal
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G551HaarCompletionReminimization
import Rootless_Global.G552HaarCompletionProjectionLaws
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G555HaarCompletionExactOrthogonality
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G557HaarCompletionModuleLaws
import Rootless_Global.G561HaarBinaryTernaryWitness
import Rootless_Global.G571HaarComplexSpectralFiber
import Rootless_Global.G572HaarSpectralCliffordPlane
import Rootless_Global.G596MarkedShellProjector
import Rootless_Global.G598HaarHalfAnglePlane
import Rootless_Global.G599MarkedShellCliffordPlane
import Rootless_Global.G603MarkedShellSpinAction
import Rootless_Global.G637HaarRotationCoordinates
import Rootless_Global.G647HaarQuaternionLieBridge
import Rootless_Global.G658HaarMarkedLorentzRotationObstruction
import Rootless_Global.G690HaarSpectralCounting
import Rootless_Global.G708HaarAlgebraComplexClassification
import Rootless_Global.G711HaarSectorMeasureCompatibility
import Rootless_Global.G734GreenOverlapAndDtNInverse
import Rootless_Global.G741LabelledDtNReconstruction
import Rootless_Global.G743ScalarEnergyCompleteness
import Rootless_Global.G745HaarTailStrength
import TreeAnalysis.ApartnessStrength
import TreeAnalysis.CauchyData
import TreeAnalysis.CompletenessScope
import TreeAnalysis.DyadicPrecision
import TreeAnalysis.RationalOrder
import TreeAnalysis.RayDecisionPrinciples
import TreeAnalysis.RealQuotient
import TreeNumbers.PathIntegers
import TreeNumbers.PathNaturals
import TreeNumbers.PathRationalField
import TreeNumbers.PathTriples
import PaperA_Transport
import PaperA_Handedness
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let txt ← IO.FS.readFile "/home/claude/paperA12/ranges.txt"
  let mut n := 0
  let mut hit := 0
  let mut seen : NameSet := {}
  let mut bad : Array Name := #[]
  let mut prof : Std.HashMap String Nat := {}
  for l in txt.splitOn "\n" do
    let w := l.splitOn " "
    if w.length < 3 then continue
    n := n+1
    let some i := env.getModuleIdx? w[0]!.toName | logInfo m!"nomod {l}"; continue
    let a := w[1]!.toNat!; let b := w[2]!.toNat!
    let mut got := false
    for c in env.header.moduleData[i.toNat]!.constNames do
      if c.isInternal then continue
      let some r ← liftCoreM (findDeclarationRanges? c) | continue
      if r.range.pos.line ≤ b && a ≤ r.range.endPos.line then
        got := true
        if seen.contains c then continue
        seen := seen.insert c
        let ax ← liftCoreM (collectAxioms c)
        let k := toString (ax.toList.mergeSort (fun x y => x.toString ≤ y.toString))
        prof := prof.insert k ((prof.getD k 0)+1)
        if ax.any (fun x => x != ``propext && x != ``Quot.sound) then bad := bad.push c
    if got then hit := hit+1 else logInfo m!"nohit {l}"
  logInfo m!"ranges {n} hit {hit} decls {seen.toList.length} bad {bad} prof {prof.toList}"
