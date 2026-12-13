import Rootless_Global.G15FiniteVariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- Finite-leaf response is derived from the shared rational number foundation.
-- No local star or finite-chart response is used here.

def omegaFiniteLeafProjection {α : Type}
    (cs : List α) (a : α → QStar) (c : α) : QStar :=
  a c + -omegaFiniteMean cs a

theorem omegaFiniteMean_add {α : Type}
    (cs : List α) (a b : α → QStar) :
    omegaFiniteMean cs (fun c => a c + b c) =
      omegaFiniteMean cs a + omegaFiniteMean cs b := by
  unfold omegaFiniteMean
  rw [sumL_add, left_distrib]

theorem omegaFiniteMean_mul_left {α : Type}
    (cs : List α) (q : QStar) (a : α → QStar) :
    omegaFiniteMean cs (fun c => q * a c) = q * omegaFiniteMean cs a := by
  unfold omegaFiniteMean
  rw [sumL_mul_left]
  calc
    inv (natCast (countL cs)) * (q * sumL cs a) =
        (inv (natCast (countL cs)) * q) * sumL cs a :=
      (mul_assoc _ _ _).symm
    _ = (q * inv (natCast (countL cs))) * sumL cs a := by
      rw [mul_comm (inv (natCast (countL cs))) q]
    _ = q * (inv (natCast (countL cs)) * sumL cs a) :=
      mul_assoc _ _ _

theorem omegaFiniteLeafProjection_add {α : Type}
    (cs : List α) (a b : α → QStar) (c : α) :
    omegaFiniteLeafProjection cs (fun x => a x + b x) c =
      omegaFiniteLeafProjection cs a c + omegaFiniteLeafProjection cs b c := by
  unfold omegaFiniteLeafProjection
  rw [omegaFiniteMean_add, neg_add, add_add_add_comm]

theorem omegaFiniteLeafProjection_mul_left {α : Type}
    (cs : List α) (q : QStar) (a : α → QStar) (c : α) :
    omegaFiniteLeafProjection cs (fun x => q * a x) c =
      q * omegaFiniteLeafProjection cs a c := by
  unfold omegaFiniteLeafProjection
  rw [omegaFiniteMean_mul_left, left_distrib, mul_neg]

theorem omegaFiniteLeafProjection_balance {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs) (a : α → QStar) :
    sumL cs (omegaFiniteLeafProjection cs a) = 𝟘 := by
  let m := omegaFiniteMean cs a
  have hb : sumL cs (fun c => m + -a c) = 𝟘 :=
    omegaFiniteMean_balance cs hne a
  have ht : sumL cs (omegaFiniteLeafProjection cs a) =
      -sumL cs (fun c => m + -a c) := by
    calc
      sumL cs (omegaFiniteLeafProjection cs a) =
          sumL cs (fun c => -(m + -a c)) := by
        apply sumL_congr
        intro c _
        exact (CRing.neg_sub' (a c) m).symm
      _ = -sumL cs (fun c => m + -a c) := sumL_neg cs _
  rw [ht, hb, neg_zero]

theorem omegaFiniteLeafProjection_mean_zero {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs) (a : α → QStar) :
    omegaFiniteMean cs (omegaFiniteLeafProjection cs a) = 𝟘 := by
  unfold omegaFiniteMean
  rw [omegaFiniteLeafProjection_balance cs hne a, mul_zero]

theorem omegaFiniteLeafProjection_idempotent {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs) (a : α → QStar) (c : α) :
    omegaFiniteLeafProjection cs (omegaFiniteLeafProjection cs a) c =
      omegaFiniteLeafProjection cs a c := by
  change omegaFiniteLeafProjection cs a c +
      -omegaFiniteMean cs (omegaFiniteLeafProjection cs a) =
        omegaFiniteLeafProjection cs a c
  rw [omegaFiniteLeafProjection_mean_zero cs hne a, neg_zero, add_zero]

theorem omegaFiniteLeafProjection_kernel {α : Type}
    (cs : List α) (a : α → QStar)
    (hzero : ∀ c, InL c cs → omegaFiniteLeafProjection cs a c = 𝟘) :
    ∀ c, InL c cs → a c = omegaFiniteMean cs a := by
  intro c hc
  exact (LocalStar.sub_eq_zero_iff (a c) (omegaFiniteMean cs a)).mp
    (hzero c hc)

private theorem omegaFiniteSquareCentered (a m : QStar) :
    (m + -a) * (m + -a) =
      a * (a + -m) + m * (m + -a) := by
  have hn : a + -m = -(m + -a) := (CRing.neg_sub' a m).symm
  calc
    (m + -a) * (m + -a) =
        m * (m + -a) + (-a) * (m + -a) :=
      right_distrib _ _ _
    _ = m * (m + -a) + a * (a + -m) := by
      rw [hn, mul_neg, neg_mul]
    _ = a * (a + -m) + m * (m + -a) := add_comm _ _

theorem omegaFiniteLeafEnergy_quadratic {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs) (a : α → QStar) :
    sumL cs (fun c =>
      (omegaFiniteMean cs a + -a c) * (omegaFiniteMean cs a + -a c)) =
      sumL cs (fun c => a c * omegaFiniteLeafProjection cs a c) := by
  let m := omegaFiniteMean cs a
  have hb : sumL cs (fun c => m + -a c) = 𝟘 :=
    omegaFiniteMean_balance cs hne a
  calc
    sumL cs (fun c => (m + -a c) * (m + -a c)) =
        sumL cs (fun c => a c * (a c + -m) + m * (m + -a c)) := by
      apply sumL_congr
      intro c _
      exact omegaFiniteSquareCentered (a c) m
    _ = sumL cs (fun c => a c * (a c + -m)) +
          m * sumL cs (fun c => m + -a c) := by
      rw [sumL_add, sumL_mul_left]
    _ = sumL cs (fun c => a c * omegaFiniteLeafProjection cs a c) := by
      rw [hb, mul_zero, add_zero]
      rfl

end Rootless
end LocalStar
