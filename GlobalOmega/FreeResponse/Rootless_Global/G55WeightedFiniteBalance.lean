import Rootless_Global.G15FiniteVariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Sum of rational primitive or already-derived effective conductances. -/
def omegaWeightedTotal {α : Type} (L : List α) (w : α → QStar) : QStar :=
  sumL L w

/-- The first weighted moment, with no normalisation silently assumed. -/
def omegaWeightedMoment {α : Type} (L : List α)
    (w a : α → QStar) : QStar :=
  sumL L (fun x => w x * a x)

/-- A weighted centre; subsequent results explicitly require positive total weight. -/
def omegaWeightedCenter {α : Type} (L : List α)
    (w a : α → QStar) : QStar :=
  inv (omegaWeightedTotal L w) * omegaWeightedMoment L w a

/-- Nonnegative conductances with one strictly positive branch have positive sum. -/
theorem omegaWeightedTotal_pos {α : Type} (L : List α)
    (w : α → QStar)
    (hw : ∀ x, InL x L → 𝟘 ≤ w x)
    (x : α) (hx : InL x L) (hxpos : 𝟘 < w x) :
    𝟘 < omegaWeightedTotal L w := by
  unfold omegaWeightedTotal
  exact sumL_pos hw hx (ne_of_lt hxpos).symm

/-- The centre solves the exact first-moment equation, without analysis. -/
theorem omegaWeightedCenter_moment {α : Type}
    (L : List α) (w a : α → QStar)
    (hC : omegaWeightedTotal L w ≠ 𝟘) :
    omegaWeightedTotal L w * omegaWeightedCenter L w a =
      omegaWeightedMoment L w a := by
  unfold omegaWeightedCenter
  rw [← mul_assoc, LocalStar.mul_inv_self hC, one_mul]

/-- Weighted Kirchhoff balance, proved using only the common Foundation sums. -/
theorem omegaWeightedCenter_balance {α : Type}
    (L : List α) (w a : α → QStar)
    (hC : omegaWeightedTotal L w ≠ 𝟘) :
    sumL L (fun x => w x * (omegaWeightedCenter L w a + -a x)) = 𝟘 := by
  have hsplit (m : QStar) :
      sumL L (fun x => w x * (m + -a x)) =
        omegaWeightedTotal L w * m + -omegaWeightedMoment L w a := by
    calc
      sumL L (fun x => w x * (m + -a x)) =
          sumL L (fun x => w x * m + -(w x * a x)) := by
        apply sumL_congr
        intro x _
        rw [left_distrib, mul_neg]
      _ = sumL L (fun x => w x * m) +
            -sumL L (fun x => w x * a x) := sumL_sub L _ _
      _ = omegaWeightedTotal L w * m + -omegaWeightedMoment L w a := by
        rw [sumL_mul_right]
        rfl
  rw [hsplit, omegaWeightedCenter_moment L w a hC, add_neg_cancel]

end Rootless
end LocalStar
