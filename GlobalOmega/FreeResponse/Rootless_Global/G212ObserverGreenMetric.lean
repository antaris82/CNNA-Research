import Rootless_Global.G200GreenThreePoint

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaGreen_diagonal_unconditional
    (a x : OmegaNode TreeN.zero) :
    omegaGreenUnitColumn a x x = natCast (omegaComputedDistance a x) := by
  by_cases h : a = x
  · subst x
    rw [omegaGreenUnitColumn_self_zero, omegaComputedDistance_self_zero]
    rfl
  · exact omegaGreenUnitColumn_diagonal_distance a x h

theorem omegaGreen_double_distance_unconditional
    (a x y : OmegaNode TreeN.zero) :
    (omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) +
      natCast (omegaComputedDistance x y) =
    natCast (omegaComputedDistance a x) + natCast (omegaComputedDistance a y) := by
  let D : QStar := natCast (omegaComputedDistance x y)
  let A : QStar := natCast (omegaComputedDistance a x)
  let B : QStar := natCast (omegaComputedDistance a y)
  have hG := omegaGreen_three_distance a x y
  have hdouble : omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y =
      A + B + -D := by
    calc
      omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y =
          (𝟙 + 𝟙) * omegaGreenUnitColumn a x y :=
        (LocalStar.two_mul' _).symm
      _ = (𝟙 + 𝟙) * (inv (𝟙 + 𝟙) * (A + B + -D)) := by
        rw [hG]
      _ = A + B + -D := by
        rw [← mul_assoc, LocalStar.mul_inv_self (LocalStar.two_ne_zero' (K := QStar)), one_mul]
  calc
    (omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) + D =
        (A + B + -D) + D := by rw [hdouble]
    _ = A + B := LocalStar.sub_add_cancel' (A + B) D

theorem omegaGreen_recovers_terminal_distance
    (a x y : OmegaNode TreeN.zero) :
    natCast (omegaComputedDistance x y) =
      (omegaGreenUnitColumn a x x + omegaGreenUnitColumn a y y) +
        -(omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) := by
  have h := omegaGreen_double_distance_unconditional a x y
  have he : natCast (omegaComputedDistance x y) +
       (omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) =
       natCast (omegaComputedDistance a x) + natCast (omegaComputedDistance a y) := by
    calc
      _ = (omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) +
          natCast (omegaComputedDistance x y) := add_comm _ _
      _ = _ := h
  calc
    natCast (omegaComputedDistance x y) =
        (natCast (omegaComputedDistance x y) +
          (omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y)) +
          -(omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) :=
      (CRing.add_sub_cancel_right _ _).symm
    _ = (natCast (omegaComputedDistance a x) + natCast (omegaComputedDistance a y)) +
          -(omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) := by rw [he]
    _ = (omegaGreenUnitColumn a x x + omegaGreenUnitColumn a y y) +
          -(omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) := by
      rw [omegaGreen_diagonal_unconditional a x,
        omegaGreen_diagonal_unconditional a y]

private theorem omegaGreen_exchange_sub_add (A B C : QStar) :
    (A + -C) + B = (B + -C) + A := by
  calc
    (A + -C) + B = A + (B + -C) := by
      rw [add_assoc, add_comm (-C) B]
    _ = (B + -C) + A := add_comm _ _

theorem omegaGreen_anchor_covariance_doubled
    (a p x y : OmegaNode TreeN.zero) :
    ((omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) +
        (natCast (omegaComputedDistance p x) + natCast (omegaComputedDistance p y))) =
    ((omegaGreenUnitColumn p x y + omegaGreenUnitColumn p x y) +
        (natCast (omegaComputedDistance a x) + natCast (omegaComputedDistance a y))) := by
  let A : QStar := natCast (omegaComputedDistance a x) + natCast (omegaComputedDistance a y)
  let B : QStar := natCast (omegaComputedDistance p x) + natCast (omegaComputedDistance p y)
  let D : QStar := natCast (omegaComputedDistance x y)
  have ha : omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y = A + -D := by
    have h := omegaGreen_double_distance_unconditional a x y
    calc
      _ = ((omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) + D) + -D :=
        (CRing.add_sub_cancel_right _ _).symm
      _ = A + -D := by rw [h]
  have hp : omegaGreenUnitColumn p x y + omegaGreenUnitColumn p x y = B + -D := by
    have h := omegaGreen_double_distance_unconditional p x y
    calc
      _ = ((omegaGreenUnitColumn p x y + omegaGreenUnitColumn p x y) + D) + -D :=
        (CRing.add_sub_cancel_right _ _).symm
      _ = B + -D := by rw [h]
  calc
    (omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y) + B =
        (A + -D) + B := by rw [ha]
    _ = (B + -D) + A := omegaGreen_exchange_sub_add A B D
    _ = (omegaGreenUnitColumn p x y + omegaGreenUnitColumn p x y) + A := by rw [hp]

end Rootless
end LocalStar
