import Rootless_Global.G55WeightedFiniteBalance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The energy of a weighted collection of already-derived branch responses. -/
def omegaWeightedSquareEnergy {α : Type} (L : List α)
    (w a : α → QStar) (z : QStar) : QStar :=
  sumL L (fun x => w x * ((z + -a x) * (z + -a x)))

/-- Apply the shared unweighted square identity to one weighted branch. -/
theorem omegaWeightedSquareShift (w a m z : QStar) :
    w * ((z + -a) * (z + -a)) =
      w * ((m + -a) * (m + -a)) +
      w * ((z + -m) * (z + -m)) +
      (𝟙 + 𝟙) * ((z + -m) * (w * (m + -a))) := by
  have hc :
      w * ((𝟙 + 𝟙) * ((z + -m) * (m + -a))) =
        (𝟙 + 𝟙) * ((z + -m) * (w * (m + -a))) := by
    calc
      w * ((𝟙 + 𝟙) * ((z + -m) * (m + -a))) =
          (w * (𝟙 + 𝟙)) * ((z + -m) * (m + -a)) :=
        (mul_assoc _ _ _).symm
      _ = ((𝟙 + 𝟙) * w) * ((z + -m) * (m + -a)) := by
        rw [mul_comm w (𝟙 + 𝟙)]
      _ = (𝟙 + 𝟙) * (w * ((z + -m) * (m + -a))) :=
        mul_assoc _ _ _
      _ = (𝟙 + 𝟙) * ((z + -m) * (w * (m + -a))) := by
        apply congrArg (fun t : QStar => (𝟙 + 𝟙) * t)
        calc
          w * ((z + -m) * (m + -a)) =
              (w * (z + -m)) * (m + -a) := (mul_assoc _ _ _).symm
          _ = ((z + -m) * w) * (m + -a) := by
            rw [mul_comm w (z + -m)]
          _ = (z + -m) * (w * (m + -a)) := mul_assoc _ _ _
  calc
    w * ((z + -a) * (z + -a)) =
        w * (((m + -a) * (m + -a) + (z + -m) * (z + -m)) +
          (𝟙 + 𝟙) * ((z + -m) * (m + -a))) :=
      congrArg (fun t : QStar => w * t) (omegaSquareShift a m z)
    _ = _ := by rw [left_distrib, left_distrib, hc]

/-- Exact weighted variance decomposition for any finite list and weights. -/
theorem omegaWeightedVarianceDecomposition {α : Type}
    (L : List α) (w a : α → QStar) (m z : QStar) :
    omegaWeightedSquareEnergy L w a z =
      omegaWeightedSquareEnergy L w a m +
        omegaWeightedTotal L w * ((z + -m) * (z + -m)) +
        (𝟙 + 𝟙) * ((z + -m) *
          sumL L (fun x => w x * (m + -a x))) := by
  have hcross :
      sumL L (fun x => (𝟙 + 𝟙) * ((z + -m) * (w x * (m + -a x)))) =
        (𝟙 + 𝟙) * ((z + -m) * sumL L (fun x => w x * (m + -a x))) := by
    calc
      _ = (𝟙 + 𝟙) * sumL L (fun x => (z + -m) * (w x * (m + -a x))) :=
        sumL_mul_left L (𝟙 + 𝟙) _
      _ = _ := by rw [sumL_mul_left]
  unfold omegaWeightedSquareEnergy omegaWeightedTotal
  calc
    sumL L (fun x => w x * ((z + -a x) * (z + -a x))) =
        sumL L (fun x =>
          (w x * ((m + -a x) * (m + -a x)) +
            w x * ((z + -m) * (z + -m))) +
            (𝟙 + 𝟙) * ((z + -m) * (w x * (m + -a x)))) := by
        apply sumL_congr
        intro x _
        exact omegaWeightedSquareShift (w x) (a x) m z
    _ = _ := by
      rw [sumL_add, sumL_add, sumL_mul_right, hcross]

/-- Exact completion of squares at the weighted centre. -/
theorem omegaWeightedVariance_atCenter {α : Type}
    (L : List α) (w a : α → QStar)
    (hC : omegaWeightedTotal L w ≠ 𝟘) (z : QStar) :
    omegaWeightedSquareEnergy L w a z =
      omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a) +
        omegaWeightedTotal L w *
          ((z + -omegaWeightedCenter L w a) *
            (z + -omegaWeightedCenter L w a)) := by
  have hd := omegaWeightedVarianceDecomposition
    L w a (omegaWeightedCenter L w a) z
  rw [omegaWeightedCenter_balance L w a hC, mul_zero, mul_zero, add_zero] at hd
  exact hd

/-- The weighted centre globally minimises the finite branch energy. -/
theorem omegaWeightedSquareEnergy_min {α : Type}
    (L : List α) (w a : α → QStar)
    (hw : ∀ x, InL x L → 𝟘 ≤ w x)
    (hC : omegaWeightedTotal L w ≠ 𝟘) (z : QStar) :
    omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a) ≤
      omegaWeightedSquareEnergy L w a z := by
  have hd := omegaWeightedVarianceDecomposition
    L w a (omegaWeightedCenter L w a) z
  rw [omegaWeightedCenter_balance L w a hC, mul_zero, mul_zero, add_zero] at hd
  rw [hd]
  have hp : 𝟘 ≤ omegaWeightedTotal L w *
        ((z + -omegaWeightedCenter L w a) *
          (z + -omegaWeightedCenter L w a)) :=
    mul_nonneg (sumL_nonneg hw) (mul_self_nonneg _)
  have hle := add_le_add_left
    (omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a)) hp
  rw [add_zero] at hle
  exact hle

/-- Positive total conductance also forces a unique optimising centre. -/
theorem omegaWeightedSquareEnergy_unique {α : Type}
    (L : List α) (w a : α → QStar)
    (hC : 𝟘 < omegaWeightedTotal L w) (z : QStar)
    (hopt : omegaWeightedSquareEnergy L w a z ≤
      omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a)) :
    z = omegaWeightedCenter L w a := by
  let m := omegaWeightedCenter L w a
  have hne : omegaWeightedTotal L w ≠ 𝟘 := (ne_of_lt hC).symm
  have hd := omegaWeightedVarianceDecomposition L w a m z
  have hb : sumL L (fun x => w x * (m + -a x)) = 𝟘 :=
    omegaWeightedCenter_balance L w a hne
  rw [hb, mul_zero, mul_zero, add_zero] at hd
  let q : QStar := (z + -m) * (z + -m)
  have hq : omegaWeightedTotal L w * q ≤ 𝟘 := by
    let base := omegaWeightedSquareEnergy L w a m
    let extra := omegaWeightedTotal L w * q
    have hcancel : (base + extra) + -base = extra := by
      rw [add_assoc, add_comm extra (-base), ← add_assoc,
        add_neg_cancel, zero_add]
    have hh := add_le_add_right (-base) hopt
    change omegaWeightedSquareEnergy L w a z + -base ≤ base + -base at hh
    rw [hd, hcancel, add_neg_cancel] at hh
    exact hh
  have hnon : 𝟘 ≤ omegaWeightedTotal L w * q :=
    mul_nonneg (le_of_lt hC) (mul_self_nonneg _)
  have heq : omegaWeightedTotal L w * q = 𝟘 :=
    TOField.le_antisymm hq hnon
  have hq0 : q = 𝟘 := by
    match decEqK q 𝟘 with
    | isTrue e => exact e
    | isFalse ne => exact absurd heq (mul_ne_zero' hne ne)
  have hz : z + -m = 𝟘 := eq_zero_of_mul_self_eq_zero hq0
  exact (LocalStar.sub_eq_zero_iff z m).mp hz

end Rootless
end LocalStar
