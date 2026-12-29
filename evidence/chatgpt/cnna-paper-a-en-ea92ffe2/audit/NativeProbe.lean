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
open Lean Elab Command
def anchors : List (Name × Nat × Nat) := [
(`ConsolidatedR51.PinnedCompletenessNecessary,20,20),
(`ConsolidatedR51.PinnedCompletenessNecessary,20,29),
(`ConsolidatedR53.PinnedCompletionExactStrength,22,37),
(`ConsolidatedR67.HaarCompletenessSandwich,273,277),
(`LocalStar.BarycentricChoiceRetract,48,48),
(`LocalStar.ResponseFullLieClassification,61,61),
(`LocalStar.ResponseLorentzB13BasisNondegenerate,71,79),
(`LocalStar.ResponseLorentzB13Carrier,24,31),
(`LocalStar.ResponseLorentzB13Core,17,34),
(`LocalStar.ResponseLorentzB13Core,74,77),
(`LocalStar.ResponseLorentzB13GramMatrix,33,49),
(`LocalStar.ResponseLorentzB13SignAmbiguity,12,29),
(`LocalStar.ResponseLorentzB13SpanReconstruction,163,180),
(`LocalStar.ResponseLorentzB13SpectralCarrier,37,68),
(`LocalStar.ResponseLorentzDefect,25,25),
(`LocalStar.ResponseLorentzDefect,126,134),
(`LocalStar.ResponseLorentzDefect,145,167),
(`LocalStar.ResponseLorentzDiagonalSymmetry,15,48),
(`LocalStar.ResponseLorentzFormSpec,29,29),
(`LocalStar.ResponseLorentzFormSpec,29,51),
(`LocalStar.ResponseLorentzUniqueness,73,81),
(`LocalStar.ResponseLorentzUniqueness,125,135),
(`LocalStar.ResponsePLieClassification,309,327),
(`LocalStar.TreeDirichlet,438,450),
(`LocalStar.ZornInformation,71,93),
(`Phase3_0001.Reduction,93,102),
(`Phase3_0001.Reduction,106,131),
(`Phase3_0002.Arity,76,97),
(`Phase3_0002.ArityChain,11,33),
(`Phase3_0006.ChainHilbert,133,138),
(`Phase3_0006.ChainHilbert,144,150),
(`Phase3_0007.PairedSeries,65,67),
(`Phase3_0008.PairSpace,108,114),
(`Phase3_0008.PairSpace,189,196),
(`Phase3_0008.PairSpace,238,260),
(`Phase3_0008.PairSpace,262,270),
(`Phase3_0008.PairSpaceLaws,130,142),
(`Phase3_0008.PairSpaceLaws,159,161),
(`Phase3_0009.ComplexModule,78,101),
(`Phase3_0009.ComplexModule,98,101),
(`Phase3_0009.ComplexModule,108,118),
(`Phase3_0010.PresentedClosure,100,109),
(`Phase3_0011.ResponseComplexClosure,77,90),
(`Phase3_0013.OrderedPair,51,55),
(`Phase3_0013.OrderedPair,81,97),
(`Phase3_0015.PairQuadraticScore,71,80),
(`Phase3_0019.ParityObstruction,41,66),
(`Phase3_0020.CofinalOptimality,22,23),
(`Phase3_0022.SignActions,164,174),
(`Phase3_0024.SignCompleteness,29,38),
(`Phase3_0045.ProjectiveOrientation,164,176),
(`Phase3_0054.GlobalProjectorMap,101,111),
(`Phase3_0091.SpectralTrace,125,157),
(`Phase3_0092.WaveCore,97,105),
(`Phase3_0100.GlobalCommutant,50,82),
(`Phase3_0100.GlobalCommutant,87,117),
(`Phase3_0100.GlobalCommutant,134,147),
(`Phase3_0125.QuaternionFixture,39,39),
(`Phase3_0137.ZornQuaternion,31,45),
(`Phase3_0137.ZornQuaternion,55,57),
(`Phase3_0137.ZornQuaternion,69,74),
(`Phase3_0148.GenesisEdgePreparation,19,63),
(`Phase3_0148.GenesisEdgePreparation,65,73),
(`Phase3_0148.GenesisResponseOrder,17,46),
(`Phase3_0148.GenesisResponseOrder,72,92),
(`Phase3_0148.GenesisResponseOrder,111,161),
(`Phase3_0148.ResponseComplementNet,20,36),
(`Phase3_0148.ResponseComplementNet,38,60),
(`Phase3_0148.ResponseComplementNet,70,101),
(`Phase3_0148.ResponseComplementNet,117,123),
(`Phase3_0148.ResponseComplementNet,188,208),
(`Phase3_0148.ResponseComplementNet,259,275),
(`Phase3_0148.ResponseComplementNet,277,301),
(`Phase3_0163.ComplementInteraction,46,66),
(`Phase3_0163.ComplementInteraction,46,77),
(`Phase3_0163.ComplementInteraction,68,77),
(`Phase3_0163.ComplementInteraction,122,141),
(`Phase3_0163.ComplementInteraction,156,181),
(`Phase3_0180.GenesisResponseComplementAtlas,18,55),
(`Phase3_0180.GenesisResponseComplementAtlas,57,67),
(`Phase3_0181.GenesisComplementReconstruction,49,64),
(`Phase3_0181.GenesisComplementReconstruction,78,105),
(`Phase3_0190.GenesisFoilSelectionNoGo,129,129),
(`Phase3_0197.R221SignedSplitP55Plane,54,81),
(`Phase3_0201.FoilO6TaperedWindow,21,29),
(`Phase3_0201.FoilO6TaperedWindow,50,63),
(`Phase3_0244.CL205GCount,163,170),
(`Phase3_0244.CL205GCount,275,335),
(`Phase3_0244.CL205GFiniteResponse,76,85),
(`Phase3_0244.CL205GFiniteResponse,111,119),
(`Phase3_0244.CL205GGlobalClock,123,133),
(`Phase3_0244.CL205GGlobalClock,141,149),
(`Phase3_0244.CL205GGlobalClock,271,294),
(`Phase3_0244.CL205GO6Core,52,63),
(`Phase3_0244.CL205GO6Core,84,95),
(`Phase3_0244.CL205GO6Core,97,108),
(`Phase3_0244.CL205GO6Core,172,198),
(`Phase3_0250.CL160ArmVacuum,38,65),
(`Phase3_0250.CL160ArmVacuum,126,131),
(`Phase3_0250.CL160ArmVacuum,165,177),
(`Phase3_0250.CL160NativeO6Concurrent,80,96),
(`Phase3_0250.CL160NativeSamplingMoment,249,249),
(`Phase3_0250.CL160NativeSamplingMoment,299,305),
(`Phase3_0251.CR270e0dabHaarFlight,85,95),
(`Phase3_0251.CR270e0dabHaarFlight,97,102),
(`Phase3_0251.CR270e0dabHaarFlight,108,113),
(`Phase3_0251.CR270e0dabHaarFlight,115,130),
(`Phase3_0251.CR270e0dabHaarFlight,132,137),
(`Phase3_0251.CR270e0dabHaarScreen,86,98),
(`Phase3_0251.CR270e0dabHaarScreen,92,117),
(`Phase3_0251.CR270e0dabHaarScreen,167,169),
(`Phase3_0251.CR270e0dabHaarScreen,188,215),
(`Phase3_0251.CR270e0dabHaarScreen,199,218),
(`Phase3_0251.CR270e0dabHaarScreen,216,233),
(`Phase3_0251.CR270e0dabNullScreen,38,102),
(`Phase3_0251.CR270e0dabNullScreen,64,69),
(`Phase3_0251.CR270e0dabNullScreen,76,103),
(`Phase3_0251.CR270e0dabPairedRadiation,112,125),
(`Phase3_0252.CRbb48f6c0LoopCharacters,29,31),
(`Phase3_0253.CR5901637bMemoryGeometry,163,168),
(`Phase3_0253.CR5901637bMemoryLaw,32,41),
(`Phase3_0253.CR5901637bMemoryLaw,177,182),
(`Phase3_0254.CR53d36368BankEigen,29,36),
(`Phase3_0254.CR53d36368BankEigen,148,151),
(`Phase3_0254.CR53d36368BankEigen,148,178),
(`Phase3_0254.CR53d36368BankEigen,175,178),
(`Phase3_0254.CR53d36368HelicityTest,91,112),
(`Phase3_0254.CR53d36368OrbitPoisson,20,28),
(`Phase3_0254.CR53d36368OrbitPoisson,72,82),
(`Phase3_0254.CR53d36368PhasePackets,27,37),
(`Phase3_0254.CR53d36368PhasePackets,39,78),
(`Phase3_0254.CR53d36368TimeDensity,26,36),
(`Phase3_0254.CR53d36368TimeDensity,103,138),
(`Phase3_0254.CR53d36368TimeDensity,107,120),
(`Phase3_0254.CR53d36368TimeDensity,135,138),
(`Phase3_0254.CR53d36368TimeDensity,144,167),
(`Phase3_0255.CR20b40093BlindCircular,32,59),
(`Phase3_0255.CR20b40093RealAnalyzer,25,28),
(`Phase3_0255.CR20b40093RealAnalyzer,75,91),
(`Phase3_0255.CR20b40093RealAnalyzer,123,137),
(`Phase3_0255.CR20b40093RealAnalyzer,146,169),
(`Phase3_0255.CR20b40093RealAnalyzer,166,169),
(`Phase3_0255.CR20b40093RealAnalyzer,268,276),
(`Phase3_0255.CR20b40093RealAnalyzer,328,338),
(`Phase3_0261.CL288NativeBinaryPhaseCounter,191,210),
(`Phase3_0261.CL288NativeBinaryPhaseCounter,227,248),
(`Phase3_0263.FixedCarrierClock,25,36),
(`Phase3_0263.FixedCarrierClockLimit,94,107),
(`Phase3_0263.FixedChordLimit,22,24),
(`Phase3_0263.FixedChordWeak,135,145),
(`Phase3_0263.NativePhaseLimit,20,21),
(`Phase3_0263.NativePhaseLimit,133,143),
(`PrimitiveTree.UnaryPaths,13,17),
(`RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs,60,70),
(`RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer,26,34),
(`RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer,77,95),
(`RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift,1203,1206),
(`RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift,1357,1364),
(`RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput,17,28),
(`RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation,9,9),
(`RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors,195,209),
(`RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors,248,290),
(`RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors,306,351),
(`RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors,354,391),
(`RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance,25,35),
(`RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum,40,61),
(`RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum,63,70),
(`RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum,71,79),
(`RESEARCH_R249_GENERAL_BLOCKS.R249_BlockDensity,14,20),
(`RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing,98,143),
(`RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing,145,148),
(`RESEARCH_R250_PERIOD_CLASSIFICATION.R250_ExceptionArithmetic,160,200),
(`RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic,22,49),
(`RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic,86,94),
(`RESEARCH_R250_PERIOD_CLASSIFICATION.R250_QuarterResponse,47,71),
(`RESEARCH_R250_PERIOD_CLASSIFICATION.R250_QuarterResponse,73,93),
(`RESEARCH_R250_PERIOD_CLASSIFICATION.R250_QuarterResponse,130,141),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251C_DihedralNormalForms,210,215),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251C_DihedralNormalForms,257,277),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry,13,21),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry,23,25),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry,146,163),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods,122,134),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods,136,151),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods,166,213),
(`RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods,220,230),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity,313,341),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_PathSupport,19,32),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,73,109),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,137,139),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,137,143),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,141,143),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,157,172),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,187,191),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,187,207),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,205,223),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport,209,223),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport,46,81),
(`RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport,83,86),
(`Rootless_Ends.H0CommonPast,30,44),
(`Rootless_Ends.H1e7eDirectionalEndInjection,6,41),
(`Rootless_F0_A0.PrimitiveOmegaCore,823,850),
(`Rootless_F0_A0.PrimitiveOmegaCore,852,874),
(`Rootless_F0_A0.PrimitiveOmegaCore,918,927),
(`Rootless_F0_A0.PrimitiveOmegaCore,929,936),
(`Rootless_F0_A0.PrimitiveOmegaCore,1032,1065),
(`Rootless_F0_A0.PrimitiveOmegaCore,1177,1181),
(`Rootless_F0_A0.PrimitiveOmegaCore,1183,1190),
(`Rootless_F0_A0.PrimitiveOmegaCore,1192,1194),
(`Rootless_F0_A0.PrimitiveOmegaCore,1215,1226),
(`Rootless_F0_A0.PrimitiveOmegaCore,1349,1353),
(`Rootless_F0_A0.PrimitiveOmegaCore,1594,1594),
(`Rootless_Global.G0aFiniteFluxGate,83,86),
(`Rootless_Global.G0bEnergyDomain,12,22),
(`Rootless_Global.G0bEnergyDomain,70,73),
(`Rootless_Global.G0cFiniteResponseCharts,10,25),
(`Rootless_Global.G0dPrimitiveTranslation,13,23),
(`Rootless_Global.G0dPrimitiveTranslation,91,97),
(`Rootless_Global.G0j12IntrinsicFiniteTerminals,52,62),
(`Rootless_Global.G0j13IntrinsicEnergyResponse,14,22),
(`Rootless_Global.G0j13IntrinsicEnergyResponse,43,51),
(`Rootless_Global.G0j19IntrinsicDtNEntries,125,138),
(`Rootless_Global.G0j20IntrinsicDtNMatrixAction,181,212),
(`Rootless_Global.G0j21IntrinsicTerminalElimination,131,156),
(`Rootless_Global.G0j22IntrinsicSchurRefinement,197,215),
(`Rootless_Global.G0j25NestedExteriorBackreaction,39,59),
(`Rootless_Global.G0j28ExactPrimitiveEnergy,123,136),
(`Rootless_Global.G0j29GlobalExactEnergyGap,217,236),
(`Rootless_Global.G0j30EnergyCauchyCriterion,19,29),
(`Rootless_Global.G0j30EnergyCauchyCriterion,114,118),
(`Rootless_Global.G0j36ConstructiveLimitPotential,207,212),
(`Rootless_Global.G0kFiniteOmegaSlices,8,13),
(`Rootless_Global.G0kFiniteOmegaSlices,29,41),
(`Rootless_Global.G0kFiniteOmegaSlices,79,79),
(`Rootless_Global.G0tPrimitiveEdgeCut,323,328),
(`Rootless_Global.G0uPrimitiveResponse,8,15),
(`Rootless_Global.G102AdjacentStarOverlap,13,31),
(`Rootless_Global.G141OmegaHistoricalDualSchurGate,25,34),
(`Rootless_Global.G143OmegaFourChartZornGate,15,25),
(`Rootless_Global.G172ConstructiveFiniteOmegaSolver,118,130),
(`Rootless_Global.G173ExecutableFiniteDtN,48,55),
(`Rootless_Global.G17SiblingFreeResponse,52,52),
(`Rootless_Global.G192FiniteGradientChainStabilization,8,8),
(`Rootless_Global.G200GreenThreePoint,152,156),
(`Rootless_Global.G201CofinalTraceCompletion,8,21),
(`Rootless_Global.G201CofinalTraceCompletion,125,140),
(`Rootless_Global.G202ManyRegionGluing,275,275),
(`Rootless_Global.G209CofinalExactEnergy,8,23),
(`Rootless_Global.G209CofinalExactEnergy,56,73),
(`Rootless_Global.G20SiblingKirchhoff,11,11),
(`Rootless_Global.G221CofinalFirstHitInterface,66,80),
(`Rootless_Global.G222CofinalFirstHitEncoding,76,96),
(`Rootless_Global.G222CofinalFirstHitEncoding,152,167),
(`Rootless_Global.G223ExplicitCofinalSchedule,169,174),
(`Rootless_Global.G223ExplicitCofinalSchedule,179,192),
(`Rootless_Global.G230CofiniteSiblingPinning,47,52),
(`Rootless_Global.G233CofiniteSiblingEnergy,81,100),
(`Rootless_Global.G235FullLayerNonuniqueExtension,128,128),
(`Rootless_Global.G240FiniteTraceCofiniteLimit,111,111),
(`Rootless_Global.G240FiniteTraceCofiniteLimit,191,191),
(`Rootless_Global.G240FiniteTraceCofiniteLimit,333,333),
(`Rootless_Global.G249ResponseClockVersusHeight,38,106),
(`Rootless_Global.G257FiniteEnergyPointVariation,27,39),
(`Rootless_Global.G257FiniteEnergyPointVariation,60,71),
(`Rootless_Global.G25SiblingIntrinsicLeafOperator,17,17),
(`Rootless_Global.G282OneEdgeRealEmbedding,58,75),
(`Rootless_Global.G284IrrationalEnergyElement,19,48),
(`Rootless_Global.G370SectorCylinderCauchy,8,25),
(`Rootless_Global.G376CylinderHaarRefinement,45,58),
(`Rootless_Global.G398LevelHaarForm,146,175),
(`Rootless_Global.G398LevelHaarForm,185,201),
(`Rootless_Global.G40ConfluentTwoTerminalFreeResponse,27,66),
(`Rootless_Global.G40ConfluentTwoTerminalFreeResponse,126,131),
(`Rootless_Global.G426TrackedCylinderTrace,102,111),
(`Rootless_Global.G444HaarBoundarySpectralEnergy,91,99),
(`Rootless_Global.G444HaarBoundarySpectralEnergy,101,112),
(`Rootless_Global.G451HaarBlockDtNBridge,11,36),
(`Rootless_Global.G451HaarBlockDtNBridge,38,52),
(`Rootless_Global.G45ComputedConfluentGeodesic,59,77),
(`Rootless_Global.G465StrictHaarOperatorDomain,92,97),
(`Rootless_Global.G472StrictHaarFormDomain,136,141),
(`Rootless_Global.G478HaarRealLiftExactEnergy,128,141),
(`Rootless_Global.G526HaarDirectedStages,10,16),
(`Rootless_Global.G531HaarUnionNonDensity,19,45),
(`Rootless_Global.G537HaarAnchoredStageOrder,10,16),
(`Rootless_Global.G53PrimitiveFiniteHullVariationalEquivalence,26,34),
(`Rootless_Global.G53PrimitiveFiniteHullVariationalEquivalence,36,47),
(`Rootless_Global.G542HaarGlobalNamedEnergyLimit,11,55),
(`Rootless_Global.G546HaarTrackedEnergyCompletion,70,70),
(`Rootless_Global.G546HaarTrackedEnergyCompletion,70,86),
(`Rootless_Global.G548HaarCompletionDiagonal,108,122),
(`Rootless_Global.G550HaarCompletionBilinearEnergy,41,55),
(`Rootless_Global.G550HaarCompletionBilinearEnergy,69,112),
(`Rootless_Global.G551HaarCompletionReminimization,20,64),
(`Rootless_Global.G551HaarCompletionReminimization,55,64),
(`Rootless_Global.G552HaarCompletionProjectionLaws,27,35),
(`Rootless_Global.G554HaarCompletionScalarPairing,19,35),
(`Rootless_Global.G555HaarCompletionExactOrthogonality,82,98),
(`Rootless_Global.G555HaarCompletionExactOrthogonality,119,132),
(`Rootless_Global.G556HaarCompletionProjectionGeometry,94,106),
(`Rootless_Global.G557HaarCompletionModuleLaws,84,92),
(`Rootless_Global.G561HaarBinaryTernaryWitness,10,14),
(`Rootless_Global.G571HaarComplexSpectralFiber,10,12),
(`Rootless_Global.G572HaarSpectralCliffordPlane,15,30),
(`Rootless_Global.G572HaarSpectralCliffordPlane,48,65),
(`Rootless_Global.G596MarkedShellProjector,100,122),
(`Rootless_Global.G598HaarHalfAnglePlane,43,43),
(`Rootless_Global.G599MarkedShellCliffordPlane,10,19),
(`Rootless_Global.G599MarkedShellCliffordPlane,48,48),
(`Rootless_Global.G599MarkedShellCliffordPlane,104,104),
(`Rootless_Global.G603MarkedShellSpinAction,107,107),
(`Rootless_Global.G603MarkedShellSpinAction,136,136),
(`Rootless_Global.G637HaarRotationCoordinates,10,16),
(`Rootless_Global.G647HaarQuaternionLieBridge,49,49),
(`Rootless_Global.G658HaarMarkedLorentzRotationObstruction,10,10),
(`Rootless_Global.G690HaarSpectralCounting,17,21),
(`Rootless_Global.G708HaarAlgebraComplexClassification,12,41),
(`Rootless_Global.G708HaarAlgebraComplexClassification,65,83),
(`Rootless_Global.G711HaarSectorMeasureCompatibility,51,60),
(`Rootless_Global.G734GreenOverlapAndDtNInverse,89,89),
(`Rootless_Global.G734GreenOverlapAndDtNInverse,152,166),
(`Rootless_Global.G734GreenOverlapAndDtNInverse,197,209),
(`Rootless_Global.G741LabelledDtNReconstruction,41,45),
(`Rootless_Global.G741LabelledDtNReconstruction,145,152),
(`Rootless_Global.G741LabelledDtNReconstruction,214,234),
(`Rootless_Global.G743ScalarEnergyCompleteness,82,82),
(`Rootless_Global.G745HaarTailStrength,196,210),
(`TreeAnalysis.ApartnessStrength,107,108),
(`TreeAnalysis.ApartnessStrength,349,349),
(`TreeAnalysis.ApartnessStrength,369,369),
(`TreeAnalysis.CauchyData,40,50),
(`TreeAnalysis.CompletenessScope,294,295),
(`TreeAnalysis.CompletenessScope,299,299),
(`TreeAnalysis.CompletenessScope,315,315),
(`TreeAnalysis.DyadicPrecision,73,75),
(`TreeAnalysis.RationalOrder,380,380),
(`TreeAnalysis.RayDecisionPrinciples,112,112),
(`TreeAnalysis.RayDecisionPrinciples,125,125),
(`TreeAnalysis.RealQuotient,42,42),
(`TreeAnalysis.RealQuotient,95,95),
(`TreeNumbers.PathIntegers,91,107),
(`TreeNumbers.PathNaturals,16,28),
(`TreeNumbers.PathRationalField,24,28),
(`TreeNumbers.PathTriples,32,39)]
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
