import Rootless_Global.G316ScalarTrackedLifting
import Rootless_Global.G309DipoleInfiniteSupport
import Rootless_Global.G283ConstructiveSqrtFive

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaScaledPinnedRational_unbounded_gradient
    (U : OmegaNode TreeN.zero → QStar) (hU : omegaBoundedEnergy TreeN.zero U)
    (a : OmegaNode TreeN.zero) (α : TreeR QStar) (hα : α ≠ 𝟘)
    (h : ∀ F : List (OmegaOrientedEdge TreeN.zero),
      ∃ e, ¬ InL e F ∧ omegaEdgeDrop TreeN.zero U e ≠ 𝟘)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ e, ¬ InL e F ∧ omegaRealEdgeDrop
      (omegaPinnedRealScale α (omegaPinnedRationalPotential a U hU)).potential e ≠ 𝟘 := by
  obtain ⟨e, he, hn⟩ := h F
  refine ⟨e, he, ?_⟩
  change omegaRealEdgeDrop (omegaRealScale α
    (fun v => TreeR.ofQ (U v) + -TreeR.ofQ (U a))) e ≠ 𝟘
  rw [omegaRealEdgeDrop_scale, omegaRealEdgeDrop_shift, omegaRealEdgeDrop_ofQ]
  apply mul_ne_zero' hα
  intro hz
  apply hn
  apply TreeR.ofQ_injective
  rw [TreeR.ofQ_zero]
  exact hz

theorem omegaSqrtFive_ne_zero : omegaSqrtFiveReal ≠ 𝟘 := by
  intro h
  apply omegaSqrtFiveReal_irrational 𝟘
  rw [TreeR.ofQ_zero]
  exact h

theorem omegaSqrtFiveDipole_tracked_infinite_support
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (a : OmegaNode TreeN.zero) :
    ∃ x : OmegaTrackedEnergyQuotient a,
      omegaTrackedEnergyQuotientLimit a x =
        omegaPinnedRealScale omegaSqrtFiveReal
          (omegaPinnedRationalPotential a
            (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
            ⟨_, omegaSectorDipole_global_energy_bound b z label hl⟩) ∧
      ∀ F : List (OmegaOrientedEdge TreeN.zero),
        ∃ e, ¬ InL e F ∧ omegaRealEdgeDrop (omegaTrackedEnergyQuotientLimit a x).potential e ≠ 𝟘 := by
  obtain ⟨x, hx⟩ := omegaRealScaleRational_tracked_surjective
    (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
    (omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙)
    (omegaSectorDipole_global_energy_bound b z label hl) omegaSqrtFiveReal a
  refine ⟨x, hx, ?_⟩
  intro F
  rw [hx]
  exact omegaScaledPinnedRational_unbounded_gradient _ _ a omegaSqrtFiveReal
    omegaSqrtFive_ne_zero (omegaDipole_unbounded_gradient_support b z label hl) F

end Rootless
end LocalStar
