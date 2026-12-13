import Rootless_Global.G540HaarGlobalUnionGauge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarGlobalPinned_differenceEnergy (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p)
    (a : OmegaHaarGlobalDirectedUnion) (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (fun v => U.potential v + -(omegaHaarGlobalUnion_pinned p a).potential v) F =
      omegaRealEnergyOn (fun v => U.potential v + -omegaHaarGlobalUnion_potential a v) F := by
  let W := omegaHaarGlobalUnion_potential a
  have he : (fun v => U.potential v + -(omegaHaarGlobalUnion_pinned p a).potential v) =
      fun v => (U.potential v + -W v) + W p := by
    funext v
    change U.potential v + -(W v + -W p) = (U.potential v + -W v) + W p
    rw [neg_add,neg_neg,add_assoc]
  rw [he]
  exact omegaRealEnergyOn_shift _ _ F

def OmegaHaarGlobalGaugeApprox (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) : Prop :=
  ∀ k : TreeN, ∃ a : OmegaHaarGlobalGaugeUnion, ∀ F, NodupL F →
    omegaRealEnergyOn (fun v => U.potential v + -(omegaHaarGlobalGauge_pinned p a).potential v) F ≤ TreeR.ofQ (eps k)

theorem omegaHaarGlobalGaugeApprox_iff_global (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    OmegaHaarGlobalGaugeApprox p U ↔ OmegaHaarGlobalUnionEnergyApprox U.potential := by
  constructor
  · intro h k
    obtain ⟨a,ha⟩ := h k
    induction a using Quotient.ind with
    | _ x =>
      refine ⟨x,fun F hF => ?_⟩
      rw [← omegaHaarGlobalPinned_differenceEnergy p U x F]
      exact ha F hF
  · intro h k
    obtain ⟨a,ha⟩ := h k
    refine ⟨omegaHaarGlobalGauge_class a,fun F hF => ?_⟩
    change omegaRealEnergyOn (fun v => U.potential v + -(omegaHaarGlobalUnion_pinned p a).potential v) F ≤ TreeR.ofQ (eps k)
    rw [omegaHaarGlobalPinned_differenceEnergy]
    exact ha F hF

theorem omegaHaarGlobalGaugeApprox_iff_tailTight (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    OmegaHaarGlobalGaugeApprox p U ↔ OmegaRealTailTight U.potential :=
  (omegaHaarGlobalGaugeApprox_iff_global p U).trans (omegaHaarGlobalUnionApprox_iff_tailTight U.potential)

theorem omegaHaarGlobalGaugeApprox_rebase (p t : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    OmegaHaarGlobalGaugeApprox p U → OmegaHaarGlobalGaugeApprox t (omegaPinnedRealRebase U t) := by
  intro h k
  obtain ⟨a,ha⟩ := h k
  refine ⟨a,fun F hF => ?_⟩
  rw [← omegaHaarGlobalGauge_pinned_rebase p t a,omegaPinnedRealRebase_difference_energyOn]
  exact ha F hF

theorem omegaHaarGlobalGaugeApprox_rebase_iff (p t : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    OmegaHaarGlobalGaugeApprox t (omegaPinnedRealRebase U t) ↔ OmegaHaarGlobalGaugeApprox p U := by
  constructor
  · intro h
    have he := omegaHaarGlobalGaugeApprox_rebase t p (omegaPinnedRealRebase U t) h
    rw [omegaPinnedRealRebase_inverse] at he
    exact he
  · exact omegaHaarGlobalGaugeApprox_rebase p t U

end Rootless
end LocalStar
