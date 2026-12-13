import ConsolidatedR51.PinnedCompletenessNecessary
import Rootless_Global.G0j54EdgeCauchyApproximationScope
import Rootless_Global.G0j56EdgeGradientFamilyClosure
import Rootless_Global.G744HaarCompletionRangePrinciples
import Rootless_Global.G752DecidableWitnessSelection
import ConsolidatedR53.PinnedCompletionExactStrength

open CSR CRing TField TOField TreeR

namespace LocalStar.Rootless

private def r54FlatEdgeValues {p : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier p) (m : TreeN) : TreeR QStar :=
  omegaRealEdgeDrop (V (Scalar.pairDec m).2).potential
    (r26EdgeDecode (Scalar.pairDec m).1)

private def r54EdgeTimeIndex (e : OmegaOrientedEdge TreeN.zero) (n : TreeN) : TreeN :=
  r31PairIndex (r26EdgeIndex e) n

private theorem r54EdgeTimeIndex_decode (e : OmegaOrientedEdge TreeN.zero) (n : TreeN) :
    Scalar.pairDec (r54EdgeTimeIndex e n) = (r26EdgeIndex e, n) :=
  r31PairDecode_index (r26EdgeIndex e) n

private theorem r54EdgeTimeIndex_ge_time (e : OmegaOrientedEdge TreeN.zero) (n : TreeN) :
    TreeN.PathLE n (r54EdgeTimeIndex e n) := by
  have h := (Scalar.pairDec_le (r54EdgeTimeIndex e n)).2
  rw [r54EdgeTimeIndex_decode] at h
  exact h

private theorem r54EdgeTimeApprox
    {p : OmegaNode TreeN.zero} (V : TreeN → OmegaPinnedRealEnergyCarrier p)
    (q : TreeN → QStar)
    (hq : ∀ m, TreeR.RClose (r54FlatEdgeValues V m) (TreeR.ofQ (q m)) (eps m))
    (e : OmegaOrientedEdge TreeN.zero) (n : TreeN) :
    TreeR.RClose (omegaRealEdgeDrop (V n).potential e)
      (TreeR.ofQ (q (r54EdgeTimeIndex e n))) (eps n) := by
  have h := hq (r54EdgeTimeIndex e n)
  unfold r54FlatEdgeValues at h
  rw [r54EdgeTimeIndex_decode, r26EdgeDecode_index] at h
  exact TreeR.rclose_mono h (eps_le_eps (r54EdgeTimeIndex_ge_time e n))

theorem r54_edgeApproxData_of_choice
    {p : OmegaNode TreeN.zero} (hc : TreeR.ChoiceNN)
    (V : TreeN → OmegaPinnedRealEnergyCarrier p) :
    Nonempty (OmegaPinnedRealEdgeApproxData V) := by
  obtain ⟨q,hq⟩ := (TreeR.seqApprox_of_choice (K := QStar) hc) (r54FlatEdgeValues V)
  refine ⟨{ rational := fun e n => q (r54EdgeTimeIndex e n)
            schedule := fun _ k => k
            approximates := ?_ }⟩
  intro e k i hi
  exact TreeR.rclose_mono (r54EdgeTimeApprox V q hq e i) (eps_le_eps hi)


theorem r54_coherent_assembly_of_choice (p : OmegaNode TreeN.zero)
    (hc : TreeR.ChoiceNN) : r53CoherentEdgeLimitAssembly p := by
  intro V μ hV _
  obtain ⟨A⟩ := r54_edgeApproxData_of_choice hc V
  exact omegaPinnedRealEnergyCauchy_gradientLimit_of_approxData V μ hV A

theorem r54_global_pinned_complete_of_choice
    (p : OmegaNode TreeN.zero) (hc : TreeR.ChoiceNN) :
    r51GlobalPinnedStrongComplete p := by
  intro V μ hV
  obtain ⟨A⟩ := r54_edgeApproxData_of_choice hc V
  exact (omegaPinnedRealEnergyCauchy_strongExists_iff_gradientExists V μ hV).mpr
    (omegaPinnedRealEnergyCauchy_gradientLimit_of_approxData V μ hV A)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r54_edgeApproxData_of_choice
#print axioms LocalStar.Rootless.r54_coherent_assembly_of_choice
#print axioms LocalStar.Rootless.r54_global_pinned_complete_of_choice
