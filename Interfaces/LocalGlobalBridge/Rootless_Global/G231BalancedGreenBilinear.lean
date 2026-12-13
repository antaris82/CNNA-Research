import Rootless_Global.G227GreenDipoleAnchorInvariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaGreenBalancedPairing
    (a : OmegaNode TreeN.zero) (xs ys : List (OmegaNode TreeN.zero))
    (q r : OmegaNode TreeN.zero → QStar) : QStar :=
  sumL xs (fun x => q x * sumL ys (fun y => r y * omegaGreenUnitColumn a x y))

def omegaDistanceBalancedPairing
    (xs ys : List (OmegaNode TreeN.zero))
    (q r : OmegaNode TreeN.zero → QStar) : QStar :=
  sumL xs (fun x => q x * sumL ys (fun y => r y * natCast (omegaComputedDistance x y)))

theorem omegaGreen_inner_balanced
    (a x : OmegaNode TreeN.zero) (ys : List (OmegaNode TreeN.zero))
    (r : OmegaNode TreeN.zero → QStar) (hr : sumL ys r = 𝟘) :
    sumL ys (fun y => r y * omegaGreenUnitColumn a x y) =
      inv (𝟙 + 𝟙) *
        (sumL ys (fun y => r y * natCast (omegaComputedDistance a y)) +
          -sumL ys (fun y => r y * natCast (omegaComputedDistance x y))) := by
  have hp : ∀ y, r y * omegaGreenUnitColumn a x y =
      inv (𝟙 + 𝟙) * (r y *
        (natCast (omegaComputedDistance a x) + natCast (omegaComputedDistance a y) +
          -natCast (omegaComputedDistance x y))) := by
    intro y
    rw [omegaGreen_three_distance]
    rw [← mul_assoc, mul_comm (r y) (inv (𝟙 + 𝟙)), mul_assoc]
  rw [sumL_congr (fun y _ => hp y), sumL_mul_left]
  have hsplit : sumL ys (fun y => r y *
        (natCast (omegaComputedDistance a x) + natCast (omegaComputedDistance a y) +
          -natCast (omegaComputedDistance x y))) =
      (sumL ys r * natCast (omegaComputedDistance a x) +
        sumL ys (fun y => r y * natCast (omegaComputedDistance a y))) +
          -sumL ys (fun y => r y * natCast (omegaComputedDistance x y)) := by
    calc
      _ = sumL ys (fun y => (r y * natCast (omegaComputedDistance a x) +
            r y * natCast (omegaComputedDistance a y)) +
              -(r y * natCast (omegaComputedDistance x y))) := by
        apply sumL_congr
        intro y _
        rw [left_distrib, left_distrib, mul_neg]
      _ = _ := by rw [sumL_add, sumL_add, sumL_neg, sumL_mul_right]
  rw [hsplit, hr, zero_mul, zero_add]

theorem omegaGreenBalancedPairing_distance
    (a : OmegaNode TreeN.zero) (xs ys : List (OmegaNode TreeN.zero))
    (q r : OmegaNode TreeN.zero → QStar)
    (hq : sumL xs q = 𝟘) (hr : sumL ys r = 𝟘) :
    omegaGreenBalancedPairing a xs ys q r =
      -(inv (𝟙 + 𝟙) * omegaDistanceBalancedPairing xs ys q r) := by
  unfold omegaGreenBalancedPairing omegaDistanceBalancedPairing
  have hh : ∀ x, q x * sumL ys (fun y => r y * omegaGreenUnitColumn a x y) =
      inv (𝟙 + 𝟙) * (q x *
        (sumL ys (fun y => r y * natCast (omegaComputedDistance a y)) +
          -sumL ys (fun y => r y * natCast (omegaComputedDistance x y)))) := by
    intro x
    rw [omegaGreen_inner_balanced a x ys r hr, ← mul_assoc,
      mul_comm (q x) (inv (𝟙 + 𝟙)), mul_assoc]
  rw [sumL_congr (fun x _ => hh x), sumL_mul_left]
  have hs : sumL xs (fun x => q x *
      (sumL ys (fun y => r y * natCast (omegaComputedDistance a y)) +
        -sumL ys (fun y => r y * natCast (omegaComputedDistance x y)))) =
      sumL xs q * sumL ys (fun y => r y * natCast (omegaComputedDistance a y)) +
        -sumL xs (fun x => q x * sumL ys (fun y => r y * natCast (omegaComputedDistance x y))) := by
    calc
      _ = sumL xs (fun x => q x * sumL ys (fun y => r y * natCast (omegaComputedDistance a y)) +
        -(q x * sumL ys (fun y => r y * natCast (omegaComputedDistance x y)))) := by
          apply sumL_congr
          intro x _
          rw [left_distrib, mul_neg]
      _ = _ := by rw [sumL_add, sumL_neg, sumL_mul_right]
  rw [hs, hq, zero_mul, zero_add, mul_neg]

theorem omegaGreenBalancedPairing_anchor_independent
    (a b : OmegaNode TreeN.zero) (xs ys : List (OmegaNode TreeN.zero))
    (q r : OmegaNode TreeN.zero → QStar)
    (hq : sumL xs q = 𝟘) (hr : sumL ys r = 𝟘) :
    omegaGreenBalancedPairing a xs ys q r =
      omegaGreenBalancedPairing b xs ys q r := by
  rw [omegaGreenBalancedPairing_distance a xs ys q r hq hr,
    omegaGreenBalancedPairing_distance b xs ys q r hq hr]

theorem omegaGreenUnitColumn_symmetric_unconditional
    (a x y : OmegaNode TreeN.zero) :
    omegaGreenUnitColumn a x y = omegaGreenUnitColumn a y x := by
  rw [omegaGreen_three_distance a x y, omegaGreen_three_distance a y x,
    omegaComputedDistance_symmetric y x,
    add_comm (natCast (omegaComputedDistance a y) : QStar)
      (natCast (omegaComputedDistance a x) : QStar)]

theorem omegaGreenBalancedPairing_symmetric
    (a : OmegaNode TreeN.zero) (xs ys : List (OmegaNode TreeN.zero))
    (q r : OmegaNode TreeN.zero → QStar) :
    omegaGreenBalancedPairing a xs ys q r =
      omegaGreenBalancedPairing a ys xs r q := by
  unfold omegaGreenBalancedPairing
  calc
    _ = sumL xs (fun x => sumL ys (fun y =>
          q x * (r y * omegaGreenUnitColumn a x y))) := by
      apply sumL_congr
      intro x _
      exact (sumL_mul_left ys (q x) _).symm
    _ = sumL ys (fun y => sumL xs (fun x =>
          q x * (r y * omegaGreenUnitColumn a x y))) := sumL_swap xs ys _
    _ = sumL ys (fun y => sumL xs (fun x =>
          r y * (q x * omegaGreenUnitColumn a y x))) := by
      apply sumL_congr
      intro y _
      apply sumL_congr
      intro x _
      rw [omegaGreenUnitColumn_symmetric_unconditional a x y,
        ← mul_assoc, ← mul_assoc, mul_comm (q x) (r y)]
    _ = _ := by
      apply sumL_congr
      intro y _
      exact sumL_mul_left xs (r y) _

theorem omegaGreenBalancedPairing_linear_left
    (a : OmegaNode TreeN.zero) (xs ys : List (OmegaNode TreeN.zero))
    (q s r : OmegaNode TreeN.zero → QStar) (c : QStar) :
    omegaGreenBalancedPairing a xs ys (fun x => q x + c * s x) r =
      omegaGreenBalancedPairing a xs ys q r +
        c * omegaGreenBalancedPairing a xs ys s r := by
  unfold omegaGreenBalancedPairing
  calc
    _ = sumL xs (fun x => q x * sumL ys (fun y => r y * omegaGreenUnitColumn a x y) +
        c * (s x * sumL ys (fun y => r y * omegaGreenUnitColumn a x y))) := by
      apply sumL_congr
      intro x _
      rw [right_distrib, mul_assoc]
    _ = _ := by rw [sumL_add, sumL_mul_left]

theorem omegaGreenBalancedPairing_linear_right
    (a : OmegaNode TreeN.zero) (xs ys : List (OmegaNode TreeN.zero))
    (q r s : OmegaNode TreeN.zero → QStar) (c : QStar) :
    omegaGreenBalancedPairing a xs ys q (fun y => r y + c * s y) =
      omegaGreenBalancedPairing a xs ys q r +
        c * omegaGreenBalancedPairing a xs ys q s := by
  rw [omegaGreenBalancedPairing_symmetric a xs ys q (fun y => r y + c * s y),
    omegaGreenBalancedPairing_linear_left a ys xs r s q c,
    omegaGreenBalancedPairing_symmetric a ys xs r q,
    omegaGreenBalancedPairing_symmetric a ys xs s q]

def omegaGreenWeightedPotential
    (a : OmegaNode TreeN.zero) (xs : List (OmegaNode TreeN.zero))
    (q : OmegaNode TreeN.zero → QStar) (v : OmegaNode TreeN.zero) : QStar :=
  sumL xs (fun x => q x * omegaGreenUnitColumn a x v)

theorem omegaGreenWeightedPotential_current
    (a : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (xs : List (OmegaNode TreeN.zero)) (q h : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue a vs ha (omegaGreenWeightedPotential a xs q) h =
      sumL xs (fun x => q x * omegaIndependentBoundaryCurrentValue a vs ha
        (omegaGreenUnitColumn a x) h) := by
  induction xs with
  | nil =>
    change omegaIndependentBoundaryCurrentValue a vs ha (fun _ => 𝟘) h = 𝟘
    exact omegaCurrentValue_zero_source a vs ha h
  | cons x xs ih =>
    have hp : omegaGreenWeightedPotential a (x :: xs) q =
        (fun v => omegaGreenWeightedPotential a xs q v + q x * omegaGreenUnitColumn a x v) := by
      funext v
      change q x * omegaGreenUnitColumn a x v + omegaGreenWeightedPotential a xs q v = _
      exact add_comm _ _
    rw [hp, omegaCurrentValue_linear_source, ih]
    change _ = q x * omegaIndependentBoundaryCurrentValue a vs ha (omegaGreenUnitColumn a x) h + _
    exact add_comm _ _

theorem omegaGreenWeightedPotential_anchor_zero
    (a : OmegaNode TreeN.zero) (xs : List (OmegaNode TreeN.zero))
    (q : OmegaNode TreeN.zero → QStar)
    (hne : ∀ x, InL x xs → a ≠ x) :
    omegaGreenWeightedPotential a xs q a = 𝟘 := by
  unfold omegaGreenWeightedPotential
  apply sumL_eq_zero
  intro x hx
  rw [omegaGreenUnitColumn_anchor_zero a x (hne x hx), mul_zero]

theorem omegaGreenBalancedPairing_eq_current
    (a : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (xs ys : List (OmegaNode TreeN.zero)) (q r : OmegaNode TreeN.zero → QStar)
    (hx : ∀ x, InL x xs → InL x vs) (hxa : ∀ x, InL x xs → a ≠ x)
    (hya : ∀ y, InL y ys → a ≠ y) :
    omegaGreenBalancedPairing a xs ys q r =
      omegaIndependentBoundaryCurrentValue a vs ha
        (omegaGreenWeightedPotential a xs q) (omegaGreenWeightedPotential a ys r) := by
  rw [omegaGreenWeightedPotential_current]
  unfold omegaGreenBalancedPairing
  apply sumL_congr
  intro x hxin
  have hsub : ∀ z, InL z [a,x] → InL z vs := by
    intro z hz
    cases hz with
    | inl hz => subst z; exact ha
    | inr hz =>
      cases hz with
      | inl hz => subst z; exact hx x hxin
      | inr hz => exact False.elim hz
  rw [omegaGreenUnitColumn_current_test a x (hxa x hxin) vs hsub,
    omegaGreenWeightedPotential_anchor_zero a ys r hya, neg_zero, add_zero]
  unfold omegaGreenWeightedPotential
  apply congrArg (fun v : QStar => q x * v)
  apply sumL_congr
  intro y _
  rw [omegaGreenUnitColumn_symmetric_unconditional a x y]

end Rootless
end LocalStar
