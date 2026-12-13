import Rootless_Global.G705HaarRegionalAlgebraNet

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r185Residual_sub_fixed (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (U V : OmegaHaarNamedEnergyCompletion p) (hV : omegaHaarCompletion_reminimize p a V = V) :
    omegaHaarCompletion_residual p a (omegaHaarCompletion_difference p U V) = omegaHaarCompletion_residual p a U := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarCompletion_residual
  rw [omegaHaarCompletion_reminimize_difference p a U V,hV]
  change omegaHaarCompletion_pair p C (omegaHaarCompletion_difference p (omegaHaarCompletion_difference p U V)
      (omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p a U) V)) =
    omegaHaarCompletion_pair p C (omegaHaarCompletion_difference p U (omegaHaarCompletion_reminimize p a U))
  rw [omegaHaarCompletion_pair_difference_right p C (omegaHaarCompletion_difference p U V),
    omegaHaarCompletion_pair_difference_right p C U V,
    omegaHaarCompletion_pair_difference_right p C (omegaHaarCompletion_reminimize p a U) V,
    omegaHaarCompletion_pair_difference_right p C U (omegaHaarCompletion_reminimize p a U),neg_add,neg_neg]
  rw [add_assoc,add_left_comm (-omegaHaarCompletion_pair p C V),neg_add_cancel,add_zero]

theorem r185Residual_bestApprox (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (U V : OmegaHaarNamedEnergyCompletion p) (hV : omegaHaarCompletion_reminimize p a V = V) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_residual p a U) ≤
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U V) := by
  rw [omegaHaarCompletion_reminimize_pythagoras p a (omegaHaarCompletion_difference p U V),r185Residual_sub_fixed p a U V hV]
  have h := TreeR.add_le_add_right (omegaHaarCompletion_energy p (omegaHaarCompletion_residual p a U))
    (omegaHaarCompletion_energy_nonneg p (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_difference p U V)))
  rw [zero_add] at h
  exact h

theorem r185Residual_anchor_monotone (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_residual p d U) ≤ omegaHaarCompletion_energy p (omegaHaarCompletion_residual p a U) :=
  r185Residual_bestApprox p d U (omegaHaarCompletion_reminimize p a U) (omegaHaarCompletion_reminimize_nested_up p a d h U)

theorem r185Gauge_has_anchor (p : OmegaNode TreeN.zero) (B : OmegaHaarGlobalGaugeUnion) :
    ∃ a, omegaHaarCompletion_reminimize p a (omegaHaarCompletion_includeGauge p B) = omegaHaarCompletion_includeGauge p B := by
  induction B using Quotient.ind with
  | _ X =>
    induction X using Quotient.ind with
    | _ y =>
      exact ⟨y.1,omegaHaarCompletion_reminimize_fixesStage p y.1 y.2⟩

theorem r185Directed_response_energy (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (k : TreeN) :
    ∃ a : OmegaHaarAnchorIndex, ∀ d, OmegaHaarAnchorLE a d →
      omegaHaarCompletion_energy p (omegaHaarCompletion_residual p d U) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨B,hB⟩ := omegaHaarCompletion_includeGauge_dense p U k
  obtain ⟨a,ha⟩ := r185Gauge_has_anchor p B
  let V := omegaHaarCompletion_includeGauge p B
  have hE : omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U V) ≤ TreeR.ofQ (eps (K := QStar) k) := by
    apply (omegaHaarCompletion_energy_exact p (omegaHaarCompletion_difference p U V)).2
    intro x hx
    obtain ⟨F,hF,rfl⟩ := hx
    rw [omegaHaarCompletion_difference_pinned]
    exact hB F hF
  refine ⟨a,fun d hd => ?_⟩
  exact TreeR.le_trans (r185Residual_anchor_monotone p a d hd U)
    (TreeR.le_trans (r185Residual_bestApprox p a U V ha) hE)

theorem r185Directed_response_pair (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (k : TreeN) :
    ∃ a : OmegaHaarAnchorIndex, ∀ d, OmegaHaarAnchorLE a d →
      omegaHaarCompletion_pair p (omegaHaarCompletion_residual p d U) (omegaHaarCompletion_residual p d U) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨a,ha⟩ := r185Directed_response_energy p U k
  refine ⟨a,fun d hd => ?_⟩
  rw [omegaHaarCompletion_pair_self]
  exact ha d hd

end Rootless
end LocalStar
