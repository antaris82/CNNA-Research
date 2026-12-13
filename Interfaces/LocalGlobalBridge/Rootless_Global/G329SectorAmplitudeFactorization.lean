import Rootless_Global.G326FixedSectorDtNForms
import Rootless_Global.G298SelectedAmplitudeSupport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Effective amplitude projection onto exactly the selected sector labels.
    This is a finite-coordinate restriction on an otherwise infinite domain. -/
def omegaSectorAmplitudeRestrict (b : TreeN) (A : TreeN → QStar) : TreeN → QStar :=
  omegaSelectedAmplitude (TreeN.succ b) A

/-- Kernel relation of the effective amplitude restriction. -/
def OmegaSectorAmplitudesAgree (b : TreeN) (A B : TreeN → QStar) : Prop :=
  ∀ c, TreeN.PathLT c (TreeN.succ (TreeN.succ b)) → A c = B c

theorem omegaSectorAmplitudeRestrict_idempotent (b : TreeN) (A : TreeN → QStar) :
    omegaSectorAmplitudeRestrict b (omegaSectorAmplitudeRestrict b A) =
      omegaSectorAmplitudeRestrict b A := by
  funext c
  unfold omegaSectorAmplitudeRestrict omegaSelectedAmplitude
  by_cases h : TreeN.PathLT c (TreeN.succ (TreeN.succ b))
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

theorem omegaSectorAmplitudeRestrict_eq (b : TreeN)
    (A B : TreeN → QStar) (h : OmegaSectorAmplitudesAgree b A B) :
    omegaSectorAmplitudeRestrict b A = omegaSectorAmplitudeRestrict b B := by
  funext c
  unfold omegaSectorAmplitudeRestrict omegaSelectedAmplitude
  by_cases hc : TreeN.PathLT c (TreeN.succ (TreeN.succ b))
  · simp only [hc, ↓reduceIte, h c hc]
  · simp only [hc, ↓reduceIte]

/-- The actually constructed Omega-potential only sees the selected labels. -/
theorem omegaBalancedSidePotential_factors_selected (b : TreeN)
    (z : TreeZ) (label : TreeN) (A : TreeN → QStar) :
    omegaBalancedSidePotential (TreeN.succ b) z label
        (omegaSectorAmplitudeRestrict b A) =
      omegaBalancedSidePotential (TreeN.succ b) z label A := by
  exact omegaBalancedSidePotential_selectedAmplitude (TreeN.succ b) z label A

theorem omegaBalancedSidePotential_eq_of_selected (b : TreeN)
    (z : TreeZ) (label : TreeN) (A B : TreeN → QStar)
    (h : OmegaSectorAmplitudesAgree b A B) :
    omegaBalancedSidePotential (TreeN.succ b) z label A =
      omegaBalancedSidePotential (TreeN.succ b) z label B := by
  calc
    omegaBalancedSidePotential (TreeN.succ b) z label A =
        omegaBalancedSidePotential (TreeN.succ b) z label
          (omegaSectorAmplitudeRestrict b A) :=
        (omegaBalancedSidePotential_factors_selected b z label A).symm
    _ = omegaBalancedSidePotential (TreeN.succ b) z label
          (omegaSectorAmplitudeRestrict b B) := by
        rw [omegaSectorAmplitudeRestrict_eq b A B h]
    _ = omegaBalancedSidePotential (TreeN.succ b) z label B :=
        omegaBalancedSidePotential_factors_selected b z label B

/-- Exact factorization of *each* finite solved DtN form, not just its limit. -/
theorem omegaFixedSectorDtNForm_factor_left (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero)
    (n : TreeN) (A A' B : TreeN → QStar)
    (h : OmegaSectorAmplitudesAgree b A A') :
    omegaFixedSectorDtNForm b z label hl a n A B =
      omegaFixedSectorDtNForm b z label hl a n A' B := by
  unfold omegaFixedSectorDtNForm
  rw [omegaBalancedSidePotential_eq_of_selected b z label A A' h]

theorem omegaFixedSectorDtNForm_factor_right (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero)
    (n : TreeN) (A B B' : TreeN → QStar)
    (h : OmegaSectorAmplitudesAgree b B B') :
    omegaFixedSectorDtNForm b z label hl a n A B =
      omegaFixedSectorDtNForm b z label hl a n A B' := by
  unfold omegaFixedSectorDtNForm
  rw [omegaBalancedSidePotential_eq_of_selected b z label B B' h]

theorem omegaFixedSectorDtNForm_factor_both (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero)
    (n : TreeN) (A A' B B' : TreeN → QStar)
    (hA : OmegaSectorAmplitudesAgree b A A')
    (hB : OmegaSectorAmplitudesAgree b B B') :
    omegaFixedSectorDtNForm b z label hl a n A B =
      omegaFixedSectorDtNForm b z label hl a n A' B' := by
  calc
    _ = omegaFixedSectorDtNForm b z label hl a n A' B :=
      omegaFixedSectorDtNForm_factor_left b z label hl a n A A' B hA
    _ = omegaFixedSectorDtNForm b z label hl a n A' B' :=
      omegaFixedSectorDtNForm_factor_right b z label hl a n A' B B' hB


/-- The limiting mixed energy has exactly the same finite-coordinate kernel. -/
theorem omegaBalancedCrossEnergy_factor_left (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (A A' B : TreeN → QStar) (h : OmegaSectorAmplitudesAgree b A A') :
    omegaBalancedCrossEnergy b z label hl A B =
      omegaBalancedCrossEnergy b z label hl A' B := by
  have hp : omegaBalancedPairCross (TreeN.succ b) A B =
      omegaBalancedPairCross (TreeN.succ b) A' B := by
    unfold omegaBalancedPairCross
    apply FinSum.sumC_congr
    intro c
    rw [h c.idx c.lt]
  unfold omegaBalancedCrossEnergy
  rw [hp]

theorem omegaBalancedCrossEnergy_factor_right (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (A B B' : TreeN → QStar) (h : OmegaSectorAmplitudesAgree b B B') :
    omegaBalancedCrossEnergy b z label hl A B =
      omegaBalancedCrossEnergy b z label hl A B' := by
  have hp : omegaBalancedPairCross (TreeN.succ b) A B =
      omegaBalancedPairCross (TreeN.succ b) A B' := by
    unfold omegaBalancedPairCross
    apply FinSum.sumC_congr
    intro c
    rw [h c.idx c.lt]
  unfold omegaBalancedCrossEnergy
  rw [hp]

theorem omegaBalancedCrossEnergy_factor_both (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (A A' B B' : TreeN → QStar)
    (hA : OmegaSectorAmplitudesAgree b A A')
    (hB : OmegaSectorAmplitudesAgree b B B') :
    omegaBalancedCrossEnergy b z label hl A B =
      omegaBalancedCrossEnergy b z label hl A' B' := by
  calc
    _ = omegaBalancedCrossEnergy b z label hl A' B :=
      omegaBalancedCrossEnergy_factor_left b z label hl A A' B hA
    _ = omegaBalancedCrossEnergy b z label hl A' B' :=
      omegaBalancedCrossEnergy_factor_right b z label hl A' B B' hB

end Rootless
end LocalStar
