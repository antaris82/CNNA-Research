import Phase3_0001.CompletionContracts
import Rootless_Global.G545HaarNamedLimitTruncation
import Rootless_Global.G510CertifiedBooleanSearch

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree

def p3bsEdgeCoverIndex (e : OmegaOrientedEdge TreeN.zero) : TreeN :=
  omegaBooleanSearch_first (fun n => memB e (omegaEdgeExhaustion n)) (by
    obtain ⟨n,hn⟩ := omegaEdgeExhaustion_covers e
    exact ⟨n,(memB_iff e (omegaEdgeExhaustion n)).2 hn⟩)

theorem p3bs_edge_cover (e : OmegaOrientedEdge TreeN.zero) : InL e (omegaEdgeExhaustion (p3bsEdgeCoverIndex e)) := by
  apply (memB_iff e _).1
  unfold p3bsEdgeCoverIndex
  exact omegaBooleanSearch_first_true (fun n => memB e (omegaEdgeExhaustion n)) _

def p3bsListCoverIndex : List (OmegaOrientedEdge TreeN.zero) → TreeN
  | [] => TreeN.zero
  | e::F => TreeN.maxN (p3bsEdgeCoverIndex e) (p3bsListCoverIndex F)

theorem p3bs_list_cover (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∀ e, InL e F → InL e (omegaEdgeExhaustion (p3bsListCoverIndex F)) := by
  induction F with
  | nil => intro e h; cases h
  | cons d ds ih =>
    intro e he
    change InL e (omegaEdgeExhaustion (TreeN.maxN (p3bsEdgeCoverIndex d) (p3bsListCoverIndex ds)))
    cases he with
    | inl h =>
      subst e
      exact omegaEdgeExhaustion_nested _ _ (TreeN.le_maxN_left _ _) d (p3bs_edge_cover d)
    | inr h =>
      exact omegaEdgeExhaustion_nested _ _ (TreeN.le_maxN_right _ _) e (ih e h)

def p3bsNamedExhaustionModulus (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) (k : TreeN) : TreeN :=
  p3bsListCoverIndex (omegaHaarNamedEnergyLimit_cut p A k)

theorem p3bs_named_exterior (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) (k n : TreeN)
    (hn : TreeN.PathLE (p3bsNamedExhaustionModulus p A k) n) :
    OmegaRealPrimitiveExteriorBound (omegaHaarNamedEnergyLimit p A).potential (omegaEdgeExhaustion n) (eps k) := by
  exact omegaRealExteriorBound_cover _ (omegaHaarNamedEnergyLimit_cut p A k) (omegaEdgeExhaustion n)
    (fun e he => omegaEdgeExhaustion_nested _ _ hn e (p3bs_list_cover _ e he)) (eps k) (omegaHaarNamedEnergyLimit_cut_tail p A k)

theorem p3bs_named_residual (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) (k n : TreeN)
    (hn : TreeN.PathLE (p3bsNamedExhaustionModulus p A k) n) :
    let U := omegaHaarNamedEnergy_class p A
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (r164EdgeProjection p (omegaEdgeExhaustion n) U)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  dsimp only
  let U := omegaHaarNamedEnergy_class p A
  let F := omegaEdgeExhaustion n
  let R := r164EdgeProjection p F
  have hL : omegaHaarCompletion_energy p U ≤ omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p U).potential F + TreeR.ofQ (eps (K := QStar) k) := by
    apply (omegaHaarCompletion_energy_exact p U).2
    intro a ha
    obtain ⟨G,hG,rfl⟩ := ha
    exact omegaRealEnergyOn_le_probe_add_exterior _ F G (omegaEdgeExhaustion_nodup n) hG (eps k) (p3bs_named_exterior p A k n hn)
  rw [← p3_edge_projection_energy p F (omegaEdgeExhaustion_nodup n) U] at hL
  have hs := p3_projection_energy_split p R (r164EdgeProjection_selfAdjoint p F)
    (r164EdgeProjection_idem p F (omegaEdgeExhaustion_nodup n)) U
  change omegaHaarCompletion_energy p (R U) + omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (R U)) = omegaHaarCompletion_energy p U at hs
  rw [← hs] at hL
  have hh := TreeR.add_le_add_right (-omegaHaarCompletion_energy p (R U)) hL
  rw [add_right_comm (omegaHaarCompletion_energy p (R U)) (omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (R U))),
    add_neg_cancel,zero_add,add_right_comm (omegaHaarCompletion_energy p (R U)) (TreeR.ofQ (eps (K := QStar) k)),add_neg_cancel,zero_add] at hh
  exact hh

theorem p3bs_completion_has_modulus (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) :
    ∃ μ : TreeN → TreeN, ∀ k n, TreeN.PathLE (μ k) n →
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (r164EdgeProjection p (omegaEdgeExhaustion n) U)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  induction U using Quotient.ind with
  | _ A =>
    exact ⟨p3bsNamedExhaustionModulus p A,p3bs_named_residual p A⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bsEdgeCoverIndex
#print axioms LocalStar.Rootless.p3bs_edge_cover
#print axioms LocalStar.Rootless.p3bsListCoverIndex
#print axioms LocalStar.Rootless.p3bs_list_cover
#print axioms LocalStar.Rootless.p3bsNamedExhaustionModulus
#print axioms LocalStar.Rootless.p3bs_named_exterior
#print axioms LocalStar.Rootless.p3bs_named_residual
#print axioms LocalStar.Rootless.p3bs_completion_has_modulus
