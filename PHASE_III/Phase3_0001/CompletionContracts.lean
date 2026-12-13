import Phase3_0001.Reduction
import Rootless_Global.G593HaarFiniteEdgeProjection
import Rootless_Global.G744HaarCompletionRangePrinciples
import ConsolidatedR62.EnergyLimitCross

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

theorem p3_edge_projection_energy (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (r164EdgeProjection p F U) =
      omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p U).potential F := by
  rw [← omegaHaarCompletion_pair_self, r164EdgeProjection_selfAdjoint p F U (r164EdgeProjection p F U),
    r164EdgeProjection_idem p F hF U]
  unfold r164EdgeProjection
  rw [r164EdgeSum_pair_right]
  unfold omegaRealEnergyOn
  apply SComplex.sumRL_congr
  intro e _
  rw [r164EdgeCoord_drop] <;> rfl

theorem p3_exhaustion_residual_small (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (k : TreeN) :
    ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (r164EdgeProjection p (omegaEdgeExhaustion n) U)) ≤
        TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨N,hN⟩ := omegaHaarCompletion_exhaustion_converges p U k
  refine ⟨N,fun n hn => ?_⟩
  let F := omegaEdgeExhaustion n
  let R := r164EdgeProjection p F
  have h := (hN n hn).2
  change omegaHaarCompletion_energy p U ≤ omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p U).potential F + TreeR.ofQ (eps (K := QStar) k) at h
  rw [← p3_edge_projection_energy p F (omegaEdgeExhaustion_nodup n) U] at h
  have hs := p3_projection_energy_split p R (r164EdgeProjection_selfAdjoint p F)
    (r164EdgeProjection_idem p F (omegaEdgeExhaustion_nodup n)) U
  change omegaHaarCompletion_energy p (R U) + omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (R U)) = omegaHaarCompletion_energy p U at hs
  change omegaHaarCompletion_energy p U ≤ omegaHaarCompletion_energy p (R U) + TreeR.ofQ (eps (K := QStar) k) at h
  rw [← hs] at h
  have hh := TreeR.add_le_add_right (-omegaHaarCompletion_energy p (R U)) h
  rw [add_right_comm (omegaHaarCompletion_energy p (R U)) (omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (R U))),
    add_neg_cancel,zero_add,
    add_right_comm (omegaHaarCompletion_energy p (R U)) (TreeR.ofQ (eps (K := QStar) k)),add_neg_cancel,zero_add] at hh
  exact hh

theorem p3_named_energy_converges (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) :
    r62EnergyConverges (omegaHaarNamedEnergyCompletion_pinned p U).potential (omegaHaarCompletion_energy p U) :=
  omegaHaarCompletion_exhaustion_converges p U

theorem p3_named_representable (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) :
    r26HaarRepresentable p (omegaHaarNamedEnergyCompletion_pinned p U) :=
  ⟨U,rfl⟩

theorem p3_named_edge_naming (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) :
    r26EdgeNaming (omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U).potential) :=
  ((r26HaarRepresentable_iff_names_sup p _).mp (p3_named_representable p U)).1

theorem p3_named_gauge_approx (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) :
    OmegaHaarGlobalGaugeApprox p (omegaHaarNamedEnergyCompletion_pinned p U) :=
  (omegaHaarGlobalGaugeApprox_iff_tailTight p _).mpr (omegaHaarCompletion_tailTight p U)

theorem p3_orbit_local_contracts (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (X : OmegaHaarNamedEnergyCompletion p) :
    let U := omegaHaarCompletion_responseIterate p a d n X
    r62EnergyConverges (omegaHaarNamedEnergyCompletion_pinned p U).potential (omegaHaarCompletion_energy p X) ∧
      r26HaarRepresentable p (omegaHaarNamedEnergyCompletion_pinned p U) ∧
      r26EdgeNaming (omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U).potential) ∧
      OmegaHaarGlobalGaugeApprox p (omegaHaarNamedEnergyCompletion_pinned p U) ∧
      OmegaRealTailTight (omegaHaarNamedEnergyCompletion_pinned p U).potential := by
  dsimp only
  let U := omegaHaarCompletion_responseIterate p a d n X
  have he := p3_named_energy_converges p U
  have hE : omegaHaarCompletion_energy p U = omegaHaarCompletion_energy p X := omegaHaarCompletion_responseIterate_energy p a d n X
  rw [hE] at he
  exact ⟨he,p3_named_representable p U,p3_named_edge_naming p U,p3_named_gauge_approx p U,omegaHaarCompletion_tailTight p U⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3_edge_projection_energy
#print axioms LocalStar.Rootless.p3_exhaustion_residual_small
#print axioms LocalStar.Rootless.p3_named_energy_converges
#print axioms LocalStar.Rootless.p3_named_representable
#print axioms LocalStar.Rootless.p3_named_edge_naming
#print axioms LocalStar.Rootless.p3_named_gauge_approx
#print axioms LocalStar.Rootless.p3_orbit_local_contracts
