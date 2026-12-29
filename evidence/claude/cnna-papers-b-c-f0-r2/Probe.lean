import Lean
import BoundaryTopology.BinaryEncoding
import BoundaryTopology.Cylinders
import BoundaryTopology.ManifoldConditions
import BoundaryTopology.PrefixTopology
import BoundaryTopology.RealLineManifold
import BoundaryTopology.TopologicalObstructions
import ConsolidatedR65.ChoiceTailEnergy
import ConsolidatedR67.HaarCompletenessSandwich
import DimensionFoundation.BilinearForm
import DimensionFoundation.BoundaryLongitudinal
import DimensionFoundation.FiniteChildModule
import DimensionFoundation.FiniteSums
import DimensionFoundation.Instances
import DimensionFoundation.OmegaFiniteSupport
import DimensionFoundation.ProjectionLaws
import DimensionFoundation.TransverseBasis
import Finite_Sign.S1BirthWedge
import Finite_Sign.S5BirthLieClosure
import Foundation.WordAlgebra
import LocalStar.BarycentricCompletionProperness
import LocalStar.BarycentricFlowCauchy
import LocalStar.BarycentricMetric
import LocalStar.BarycentricTrackedFlowData
import LocalStar.HistLieImage
import LocalStar.ResponseFullLieClassification
import LocalStar.ResponseFullLieTransport
import LocalStar.ResponseGenesisActualBirthTriplet
import LocalStar.ResponseGenesisLongitudinalLieGeneration
import LocalStar.ResponseGenesisLongitudinalSixIndependenceDerived
import LocalStar.ResponseGenesisLongitudinalSixSpanning
import LocalStar.ResponsePLieClassification
import LocalStar.ResponsePLieGeneral
import Phase3_0008.PairSpace
import Phase3_0011.MatrixUnits
import Phase3_0011.ResponseExpressions
import Phase3_0013.OrderedPair
import Phase3_0024.SignCompleteness
import Phase3_0044.ProjectiveDistance
import Phase3_0045.ProjectiveOrientation
import Phase3_0058.AmbientShift
import Phase3_0060.OmegaDefectBridge
import Phase3_0062.LineHolonomy
import Phase3_0063.GeneratedTriangle
import Phase3_0089.AmbientSectorProjection
import Phase3_0090.ErrorDecomposition
import Phase3_0091.AmbientSimplification
import Phase3_0099.RankFamilyBridge
import Phase3_0100.GlobalCommutant
import Phase3_0102.AngleContinuant
import Phase3_0102.FixedArityDynamics
import Phase3_0103.BinaryBlockReadout
import Phase3_0104.BinaryAtoms
import Phase3_0107.RotationSupport
import Phase3_0117.FiniteResponseWordSpan
import Phase3_0125.MarkedChart
import Phase3_0125.QuaternionFixture
import Phase3_0126.SpinChartTransport
import Phase3_0126.SpinFaithfulness
import Phase3_0126.SpinWanderBridge
import Phase3_0137.ZornQuaternion
import Phase3_0152.PrimitiveSeedTotality
import Phase3_0152.StrongPrimitiveSeed
import Phase3_0164.GenesisCrossBargmann
import Phase3_0182.GenesisCofinalComplements
import Phase3_0198.GenesisDRPRecordLogic
import Phase3_0201.FoilR249SiblingRotations
import Phase3_0208.ExhaustionMetastability
import Phase3_0209.PairLLPO
import Phase3_0212.CL101Spectral
import Phase3_0212.CL106Phase
import Phase3_0212.CL57Native
import Phase3_0212.NativeActualCarrier
import Phase3_0212.NativeCompositionObstruction
import Phase3_0212.NativeFourObstruction
import Phase3_0212.NativeSixObstruction
import Phase3_0212.PaddingDefect
import Phase3_0222.CL220RegionalLogic
import Phase3_0222.CL220RegionalPredictionLimit
import Phase3_0244.CL205HArmBoost
import Phase3_0251.CR270e0dabNullScreen
import Phase3_0255.CR20b40093BlindCircular
import Phase3_0255.CR20b40093RealAnalyzer
import Phase3_0261.CL288FirstEventTreeN
import Phase3_0261.CL288OmegaTerminalDecision
import Phase3_0269.QuietDecisionLogic
import Phase3_0270.ReducedDecision
import PrimitiveTree.FiniteChild
import PrimitiveTree.FiniteWords
import PrimitiveTree.RootEdges
import PrimitiveTree.UnaryPaths
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
import Rootless_Global.G0j56EdgeGradientFamilyClosure
import Rootless_Global.G222CofinalFirstHitEncoding
import Rootless_Global.G311FirstHitCertificateEquivalence
import Rootless_Global.G312FirstHitSupremum
import Rootless_Global.G411NamedEdgeLifting
import Rootless_Global.G417ExplicitNestedEdgeLift
import Rootless_Global.G460HaarGraphClosedness
import Rootless_Global.G465StrictHaarOperatorDomain
import Rootless_Global.G577HistoricalMixedReflection
import Rootless_Global.G579HistoricalCliffordRelations
import Rootless_Global.G614MarkedShellConformalTransport
import Rootless_Global.G636HaarBasedMarkingHolonomy
import Rootless_Global.G638HaarMarkingOrientation
import Rootless_Global.G641HaarAdjacentAmbientRotations
import Rootless_Global.G643HaarRotationFrameCovariance
import Rootless_Global.G644HaarBivectorCoordinateBridge
import Rootless_Global.G645HaarSimpleRotationBivectors
import Rootless_Global.G647HaarQuaternionLieBridge
import Rootless_Global.G650HaarLieAngleClassification
import Rootless_Global.G652HaarMarkedLieClassification
import Rootless_Global.G654HaarTwistedSkewComparison
import Rootless_Global.G656HaarMarkedHolonomyFrame
import Rootless_Global.G657HaarHolonomyLieOperatorConnection
import Rootless_Global.G677HaarCliffordFormPencil
import Rootless_Global.G708HaarAlgebraComplexClassification
import Rootless_Global.G730HaarWordRotationObstruction
import Rootless_Global.G731HaarRotationIntertwining
import Rootless_Global.G744HaarCompletionRangePrinciples
import Rootless_Global.G745HaarTailStrength
import Rootless_Global.G751LPOUniqueBinaryChoice
import Rootless_Global.G753RestrictedComparisonsAndEnergyModuli
import Rootless_Global.G759TailCounterprecision
import Rootless_Global.G764FiniteArithFormula
import Rootless_Global.G766CompModulusDischarge
import Rootless_Global.G770ConformalTransportLieGeneration
import TreeAnalysis.ApartnessStrength
import TreeAnalysis.ApproxClosure
import TreeAnalysis.ArityCompletionTransfer
import TreeAnalysis.Canonicity
import TreeAnalysis.CauchyData
import TreeAnalysis.CauchyOps
import TreeAnalysis.CompletenessScope
import TreeAnalysis.CompletenessStrength
import TreeAnalysis.CompletionCharacterization
import TreeAnalysis.DyadicPrecision
import TreeAnalysis.FoundationsClosure
import TreeAnalysis.FractionCharacterization
import TreeAnalysis.LiftingPrinciples
import TreeAnalysis.OrderedField
import TreeAnalysis.PrimitiveDataScope
import TreeAnalysis.RationalOrder
import TreeAnalysis.RayDecisionPrinciples
import TreeAnalysis.RayEncodingSymmetry
import TreeAnalysis.RayFiniteStageCriterion
import TreeAnalysis.RealOrderApartness
import TreeAnalysis.RealQuotient
import TreeAnalysis.SupremumScope
import TreeAnalysis.TrackedExpressions
import TreeFoundation.ArityEmbeddings
import TreeFoundation.AutomorphismCounterexample
import TreeFoundation.ExtendedLevels
import TreeFoundation.InfiniteRays
import TreeFoundation.OmegaTree
import TreeFoundation.RayAutomorphism
import TreeNumbers.DepthQuotient
import TreeNumbers.FieldInterface
import TreeNumbers.FoundationsLedger
import TreeNumbers.PathFractions
import TreeNumbers.PathIntegers
import TreeNumbers.PathNaturals
import TreeNumbers.PathOrder
import TreeNumbers.PathRationalField
import TreeNumbers.PathTriples
import TreeNumbers.RationalArityIndependence
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let txt ← IO.FS.readFile "/home/claude/paperBC2/ranges.txt"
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
