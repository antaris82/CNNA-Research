import Rootless_Global.G453HaarResolvent
import Rootless_Global.G704HaarPointFormBound

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def r186ImplicitFactor (t : QStar) (q n : TreeN) : QStar := inv (𝟙 + t*omegaHaarDepthRate q n)

theorem r186ImplicitDen_pos (t : QStar) (q n : TreeN) (ht : 𝟘 ≤ t)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    𝟘 < 𝟙 + t*omegaHaarDepthRate q n :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg ht (omegaHaarDepthRate_nonneg q hq hp n)))

theorem r186Implicit_nonneg (t : QStar) (q n : TreeN) (ht : 𝟘 ≤ t)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    𝟘 ≤ r186ImplicitFactor t q n := le_of_lt (inv_pos (r186ImplicitDen_pos t q n ht hq hp))

theorem r186Implicit_le_one (t : QStar) (q n : TreeN) (ht : 𝟘 ≤ t)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : r186ImplicitFactor t q n ≤ 𝟙 := by
  have h := inv_le_inv (K := QStar) zero_lt_one (le_add_of_nonneg_right (x := (𝟙 : QStar)) (mul_nonneg ht (omegaHaarDepthRate_nonneg q hq hp n)))
  rw [inv_one] at h
  exact h

theorem r186Implicit_sq_le (t : QStar) (q n : TreeN) (ht : 𝟘 ≤ t)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    r186ImplicitFactor t q n * r186ImplicitFactor t q n ≤ 𝟙 := by
  have h := mul_le_mul_of_nonneg_left (r186Implicit_nonneg t q n ht hq hp) (r186Implicit_le_one t q n ht hq hp)
  rw [mul_one] at h
  exact le_trans h (r186Implicit_le_one t q n ht hq hp)

theorem r186Implicit_constant (t : QStar) (q : TreeN) : r186ImplicitFactor t q TreeN.zero = 𝟙 := by
  change inv (𝟙 + t*𝟘) = 𝟙
  rw [mul_zero,add_zero,inv_one]

theorem r186Implicit_strict (t : QStar) (q n : TreeN) (ht : 𝟘 < t)
    (hd : 𝟘 < omegaHaarDepthRate q n) : r186ImplicitFactor t q n < 𝟙 := by
  have h := inv_lt_inv (K := QStar) zero_lt_one (lt_add_of_pos_right (x := (𝟙 : QStar)) (mul_pos ht hd))
  rw [inv_one] at h
  exact h

def r186ImplicitStep {q : TreeN} (t : QStar) (ht : 𝟘 ≤ t) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : OmegaHaarCompletion q hq → OmegaHaarCompletion q hq :=
  omegaHaarCompletedMultiplier hq (r186ImplicitFactor t q) (fun n => r186Implicit_sq_le t q n ht hq hp)

theorem r186ImplicitStep_inverse_core {q : TreeN} (t : QStar) (ht : 𝟘 ≤ t)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (f : FinPot q) :
    FinPot.Eqv (omegaHaarLevelMultiplier (r186ImplicitFactor t q) (f.add ((omegaHaarSpectralPot f).smul t))) f := by
  intro w
  change inv (𝟙 + t*omegaHaarDepthRate q (Word.depth w)) * (f.fn w + t*(omegaHaarWordRate q w*f.fn w)) = f.fn w
  rw [← omegaHaarDepthRate_word q w]
  let d := omegaHaarDepthRate q (Word.depth w)
  have he : f.fn w + t*(d*f.fn w) = (𝟙+t*d)*f.fn w := by
    rw [right_distrib,one_mul,mul_assoc]
  change inv (𝟙+t*d) * (f.fn w + t*(d*f.fn w)) = f.fn w
  rw [he,← mul_assoc,LocalStar.inv_mul_self (ne_zero_of_pos (r186ImplicitDen_pos t q (Word.depth w) ht hq hp)),one_mul]

theorem r186ImplicitStep_commutes_core {q : TreeN} (s t : QStar) (f : FinPot q) :
    FinPot.Eqv (omegaHaarLevelMultiplier (r186ImplicitFactor s q) (omegaHaarLevelMultiplier (r186ImplicitFactor t q) f))
      (omegaHaarLevelMultiplier (r186ImplicitFactor t q) (omegaHaarLevelMultiplier (r186ImplicitFactor s q) f)) := by
  intro w
  exact mul_left_comm _ _ _

theorem r186ImplicitStep_balanced {q : TreeN} (t : QStar) (ht : 𝟘 ≤ t) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (u : OmegaHaarCompletion q hq) (h : OmegaHaarTrackedBoundary q hq u) :
    OmegaHaarTrackedBoundary q hq (r186ImplicitStep t ht hq hp u) :=
  omegaHaarCompletedMultiplier_balanced hq _ _ u h

end Rootless
end LocalStar
