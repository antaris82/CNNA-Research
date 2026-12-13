import Rootless_Global.G15FiniteVariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The energy of a list of signed voltage drops is the sum of its
    constant-mean part and a nonnegative variance.  This is the algebraic
    series law; no graph path is imported or postulated here. -/
theorem omegaSeriesEnergyDecomposition {α : Type}
    (L : List α) (hne : ∃ x, InL x L) (d : α → QStar) :
    sumL L (fun x => d x * d x) =
      sumL L (fun x =>
        (d x + -omegaFiniteMean L d) * (d x + -omegaFiniteMean L d)) +
      natCast (countL L) *
        (omegaFiniteMean L d * omegaFiniteMean L d) := by
  let m := omegaFiniteMean L d
  have hb : sumL L (fun x => m + -d x) = 𝟘 :=
    omegaFiniteMean_balance L hne d
  have hdecomp := omegaFiniteVarianceDecomposition L d m 𝟘
  rw [hb, mul_zero, mul_zero, add_zero] at hdecomp
  have hl : sumL L (fun x => (𝟘 + -d x) * (𝟘 + -d x)) =
      sumL L (fun x => d x * d x) := by
    apply sumL_congr
    intro x hx
    rw [zero_add, neg_mul_neg]
  have hm : sumL L (fun x => (m + -d x) * (m + -d x)) =
      sumL L (fun x => (d x + -m) * (d x + -m)) := by
    apply sumL_congr
    intro x hx
    calc
      (m + -d x) * (m + -d x) =
          (-(d x + -m)) * (-(d x + -m)) := by
        rw [LocalStar.neg_sub_eq]
      _ = (d x + -m) * (d x + -m) := neg_mul_neg _ _
  have hc : sumL L (fun _ => (𝟘 + -m) * (𝟘 + -m)) =
      natCast (countL L) * (m * m) := by
    calc
      sumL L (fun _ => (𝟘 + -m) * (𝟘 + -m)) =
          sumL L (fun _ => m * m) := by
            apply sumL_congr
            intro _ _
            rw [zero_add, neg_mul_neg]
      _ = natCast (countL L) * (m * m) := omegaFiniteSumConstant L (m * m)
  rw [hl, hm, hc] at hdecomp
  exact hdecomp

/-- Any finite series of primitive drops costs at least the square of its
    mean drop multiplied by the number of edges. -/
theorem omegaSeriesEnergy_lower {α : Type}
    (L : List α) (hne : ∃ x, InL x L) (d : α → QStar) :
    natCast (countL L) *
      (omegaFiniteMean L d * omegaFiniteMean L d) ≤
        sumL L (fun x => d x * d x) := by
  rw [omegaSeriesEnergyDecomposition L hne d]
  have hvar : 𝟘 ≤ sumL L (fun x =>
      (d x + -omegaFiniteMean L d) *
        (d x + -omegaFiniteMean L d)) :=
    sumL_nonneg (fun x _ => mul_self_nonneg _)
  have h := add_le_add_right
    (natCast (countL L) *
      (omegaFiniteMean L d * omegaFiniteMean L d)) hvar
  rw [zero_add] at h
  exact h

/-- Equality in the series lower bound fixes every individual primitive
    voltage drop.  This is the strictness step for a future unique Ω path. -/
theorem omegaSeriesEnergy_equality_rigidity {α : Type}
    (L : List α) (hne : ∃ x, InL x L) (d : α → QStar)
    (heq : sumL L (fun x => d x * d x) =
      natCast (countL L) *
        (omegaFiniteMean L d * omegaFiniteMean L d)) :
    ∀ x : α, InL x L → d x = omegaFiniteMean L d := by
  have hd := omegaSeriesEnergyDecomposition L hne d
  rw [heq] at hd
  have hz : sumL L (fun x =>
      (d x + -omegaFiniteMean L d) *
        (d x + -omegaFiniteMean L d)) = 𝟘 := by
    have hcancel :
      sumL L (fun x =>
        (d x + -omegaFiniteMean L d) *
          (d x + -omegaFiniteMean L d)) +
        natCast (countL L) *
          (omegaFiniteMean L d * omegaFiniteMean L d) =
        𝟘 + natCast (countL L) *
          (omegaFiniteMean L d * omegaFiniteMean L d) := by
      rw [zero_add]
      exact hd.symm
    exact CRing.add_right_cancel hcancel
  intro x hx
  have hzero := sumL_eq_zero_nonneg
    (fun y _ => mul_self_nonneg (d y + -omegaFiniteMean L d)) hz x hx
  exact (LocalStar.sub_eq_zero_iff (d x) (omegaFiniteMean L d)).mp
    (eq_zero_of_mul_self_eq_zero hzero)

end Rootless
end LocalStar
