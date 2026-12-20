import Rootless_Global.G566HaarCommutatorEnergyBound

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.MeanResponse

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p
local notation "B" => omegaHaarCompletion_pair p
local notation "Z" => omegaHaarCompletion_zero p
local notation "N" => omegaHaarCompletion_neg p
local notation "r" => (ofQ omegaHalfQ)

def weighted (a b : F) (x y : H) : H := A (S a x) (S b y)

theorem recover_first (a b : F) (hab : a+b = 𝟙) (x y : H) :
    A (weighted p a b x y) (S b (D x y)) = x := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  unfold weighted
  rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right,
    left_distrib b, mul_neg, add_add_add_comm, add_neg_cancel, add_zero,
    ← right_distrib, hab, one_mul]

theorem recover_second (a b : F) (hab : a+b = 𝟙) (x y : H) :
    D (weighted p a b x y) (S a (D x y)) = y := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  unfold weighted
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right,
    left_distrib a, mul_neg, neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add,
    ← right_distrib, add_comm b a, hab, one_mul]

theorem budget (a b : F) (hab : a+b = 𝟙) (x y : H) :
    E (weighted p a b x y) + (a*b)*E (D x y) = a*E x + b*E y := by
  let m := weighted p a b x y
  have hx : E x = B x m + b*B x (D x y) := by
    rw [← omegaHaarCompletion_pair_scale_right, ← omegaHaarCompletion_pair_add_right,
      recover_first p a b hab, omegaHaarCompletion_pair_self]
  have hy : E y = B y m + -(a*B y (D x y)) := by
    rw [← omegaHaarCompletion_pair_scale_right, ← omegaHaarCompletion_pair_difference_right,
      recover_second p a b hab, omegaHaarCompletion_pair_self]
  have hm : E m = a*B x m + b*B y m := by
    rw [← omegaHaarCompletion_pair_scale_left, ← omegaHaarCompletion_pair_scale_left,
      ← omegaHaarCompletion_pair_add_left]
    exact (omegaHaarCompletion_pair_self p m).symm
  rw [hx, hy, hm, ← omegaHaarCompletion_pair_self p (D x y),
    omegaHaarCompletion_pair_difference_left, left_distrib (a*b), mul_neg, left_distrib a,
    left_distrib b, mul_neg, ← mul_assoc, ← mul_assoc b, mul_comm b a,
    add_add_add_comm (a*B x m) (b*B y m)]

theorem output_budget (a b : F) (hab : a+b = 𝟙) (x y : H) (e : F)
    (hx : E x = e) (hy : E y = e) :
    E (weighted p a b x y) + (a*b)*E (D x y) = e := by
  rw [budget p a b hab, hx, hy, ← right_distrib, hab, one_mul]

theorem exact_iff (a b : F) (hab : a+b = 𝟙) (ha : a ≠ 𝟘) (hb : b ≠ 𝟘)
    (x y : H) (e : F) (hx : E x = e) (hy : E y = e) :
    E (weighted p a b x y) = e ↔ x = y := by
  have h := output_budget p a b hab x y e hx hy
  constructor
  · intro hm
    rw [hm] at h
    have hz : (a*b)*E (D x y) = 𝟘 := add_left_cancel (h.trans (add_zero _).symm)
    have hd := TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' ha hb)
      (hz.trans (mul_zero (a*b)).symm)
    rw [← omegaHaarCompletion_pair_self] at hd
    exact (omegaHaarCompletion_difference_zero_iff p x y).mp
      ((omegaHaarCompletion_pair_definite p _).mp hd)
  · intro he
    have hd := (omegaHaarCompletion_difference_zero_iff p x y).mpr he
    rw [← omegaHaarCompletion_pair_self p (D x y), hd,
      omegaHaarCompletion_pair_zero_right, mul_zero, add_zero] at h
    exact h

theorem strict_loss (a b : F) (hab : a+b = 𝟙) (ha : 𝟘 < a) (hb : 𝟘 < b)
    (x y : H) (e : F) (hx : E x = e) (hy : E y = e) (hd : 𝟘 < E (D x y)) :
    E (weighted p a b x y) < e := by
  have h := TreeR.add_lt_add_right (E (weighted p a b x y)) (TreeR.mul_pos (TreeR.mul_pos ha hb) hd)
  rw [zero_add, add_comm, output_budget p a b hab x y e hx hy] at h
  exact h

theorem convex_bound (a b : F) (hab : a+b = 𝟙) (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b)
    (x y : H) :
    E (weighted p a b x y) ≤ a*E x + b*E y := by
  have h := TreeR.mul_le_mul_of_nonneg_left ha hb
  rw [mul_zero] at h
  have hd := TreeR.mul_le_mul_of_nonneg_left h (omegaHaarCompletion_energy_nonneg p (D x y))
  rw [mul_zero] at hd
  have he := TreeR.add_le_add_right (E (weighted p a b x y)) hd
  rw [zero_add, add_comm, budget p a b hab x y] at he
  exact he

theorem rigid (a b : F) (hab : a+b = 𝟙) (ha : a ≠ 𝟘) (hb : b ≠ 𝟘)
    (f g : H → H) (hf : ∀ u, E (f u) = E u) (hg : ∀ u, E (g u) = E u) :
    (∀ u, E (weighted p a b (f u) (g u)) = E u) ↔ ∀ u, f u = g u := by
  constructor
  · intro h u
    exact (exact_iff p a b hab ha hb _ _ _ (hf u) (hg u)).mp (h u)
  · intro h u
    exact (exact_iff p a b hab ha hb _ _ _ (hf u) (hg u)).mpr (h u)

def mean (x y : H) : H := weighted p r r x y

def contrast (x y : H) : H := S r (D x y)

theorem half_sum : r+r = (𝟙 : F) := by
  rw [← ofQ_add, omegaHalfQ_add_self, ofQ_one]

theorem half_ne : r ≠ (𝟘 : F) := by
  intro h
  have hs := half_sum
  rw [h, zero_add] at hs
  exact TreeR.zero_ne_one hs

theorem symmetric_budget (x y : H) :
    E (mean p x y) + E (contrast p x y) = r*(E x + E y) := by
  unfold mean contrast
  rw [omegaHaarCompletion_energy_scale, budget p r r half_sum, left_distrib]

theorem symmetric_recovery (x y : H) :
    A (mean p x y) (contrast p x y) = x ∧ D (mean p x y) (contrast p x y) = y :=
  ⟨recover_first p r r half_sum x y, recover_second p r r half_sum x y⟩

theorem opposite (x : H) : mean p x (N x) = Z ∧ contrast p x (N x) = x := by
  have hm : mean p x (N x) = Z := by
    unfold mean weighted
    rw [← omegaHaarCompletion_scale_add, omegaHaarCompletion_add_neg_cancel,
      omegaHaarCompletion_scale_zeroVector]
  have hc := (symmetric_recovery p x (N x)).1
  rw [hm, omegaHaarCompletion_zero_add] at hc
  exact ⟨hm,hc⟩

theorem split_isometric_outputs (f g : H → H) (hf : ∀ u, E (f u) = E u)
    (hg : ∀ u, E (g u) = E u) (u : H) :
    E (mean p (f u) (g u)) + E (contrast p (f u) (g u)) = E u ∧
    (E (mean p (f u) (g u)) = E u ↔ f u = g u) := by
  refine ⟨?_, exact_iff p r r half_sum half_ne half_ne _ _ _ (hf u) (hg u)⟩
  rw [symmetric_budget, hf, hg, left_distrib, ← right_distrib, half_sum, one_mul]

theorem swap_iff_half (a b : F) (hab : a+b = 𝟙) (x y : H) (hne : x ≠ y) :
    weighted p a b x y = weighted p a b y x ↔ a = r ∧ b = r := by
  constructor
  · intro hm
    let d := D x y
    have hd : B d d ≠ 𝟘 := by
      intro he
      exact hne ((omegaHaarCompletion_difference_zero_iff p x y).mp
        ((omegaHaarCompletion_pair_definite p _).mp he))
    have hh := congrArg (B d) hm
    unfold weighted at hh
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right] at hh
    have he : a = b := by
      apply TreeR.mul_left_cancel_of_ne hd
      change B d (D x y)*a = B d (D x y)*b
      rw [mul_comm _ a, mul_comm _ b, omegaHaarCompletion_pair_difference_right,
        left_distrib, left_distrib, mul_neg, mul_neg]
      apply add_right_cancel (c := a*B d y + b*B d y)
      rw [add_add_add_comm, add_add_add_comm (b*B d x), neg_add_cancel, add_zero,
        add_assoc, ← add_assoc (a*B d y), add_neg_cancel, zero_add, add_comm (b*B d x)]
      exact hh
    have hhalf : a = r := by
      rw [← he] at hab
      have h := omegaRealHalf_two_mul a
      rw [omegaRealTwo_mul_eq_add, hab, mul_one] at h
      exact h.symm
    exact ⟨hhalf,he.symm.trans hhalf⟩
  · rintro ⟨ha,hb⟩
    rw [ha,hb]
    apply omegaHaarCompletion_pair_ext p
    intro u
    unfold weighted
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right, add_comm]

theorem contrast_pair (x y u v : H) :
    B (mean p x y) (mean p u v) + B (contrast p x y) (contrast p u v) =
      r*(B x u + B y v) := by
  let m := mean p u v
  let h := contrast p u v
  have hx : B x u = B x m + B x h := by
    rw [← omegaHaarCompletion_pair_add_right, (symmetric_recovery p u v).1]
  have hy : B y v = B y m + -B y h := by
    rw [← omegaHaarCompletion_pair_difference_right, (symmetric_recovery p u v).2]
  change B (A (S r x) (S r y)) m + B (S r (D x y)) h = _
  rw [hx,hy, add_add_add_comm, omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_difference_left,
    ← left_distrib, ← left_distrib]

theorem paired_outputs (f g : H → H) (hf : ∀ u v, B (f u) (f v) = B u v)
    (hg : ∀ u v, B (g u) (g v) = B u v) (u v : H) :
    B (mean p (f u) (g u)) (mean p (f v) (g v)) +
      B (contrast p (f u) (g u)) (contrast p (f v) (g v)) = B u v := by
  rw [contrast_pair, hf, hg, left_distrib, ← right_distrib, half_sum, one_mul]

end LocalStar.Rootless.MeanResponse
