import Rootless_Global.G452HaarLevelMultiplier
import LocalStar.CompCompleteness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarDepthRate (q : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => omegaHaarEnergyRate q n

theorem omegaHaarDepthRate_word (q : TreeN) (w : Word (Child q)) :
    omegaHaarDepthRate q (Word.depth w) = omegaHaarWordRate q w := by
  cases w <;> rfl

theorem omegaHaarDepthRate_nonneg (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (n : TreeN) : 𝟘 ≤ omegaHaarDepthRate q n := by
  cases n with
  | nil => exact TOField.le_refl _
  | cons c n =>
    change (𝟘 : QStar) ≤ (natCast q + -𝟙) * omegaWordLevelCount q n
    exact mul_nonneg hp (le_of_lt (omegaCylinderLevelCount_pos q n hq))

theorem omegaHaarBranching_sub_one_pos (b : TreeN) :
    (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙 := by
  change (𝟘 : QStar) < (𝟙 + natCast (TreeN.succ b)) + -𝟙
  rw [add_comm (𝟙 : QStar) (natCast (TreeN.succ b)), CRing.add_sub_cancel_right]
  exact natCast_pos (TreeN.zero_lt_succ b)

def omegaHaarResolventFactor (q n : TreeN) : QStar := inv (𝟙 + omegaHaarDepthRate q n)

theorem omegaHaarResolventDen_pos (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (n : TreeN) :
    (𝟘 : QStar) < 𝟙 + omegaHaarDepthRate q n :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (omegaHaarDepthRate_nonneg q hq hp n))

theorem omegaHaarResolventFactor_nonneg (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (n : TreeN) : 𝟘 ≤ omegaHaarResolventFactor q n :=
  le_of_lt (inv_pos (omegaHaarResolventDen_pos q hq hp n))

theorem omegaHaarResolventFactor_le_one (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (n : TreeN) : omegaHaarResolventFactor q n ≤ 𝟙 := by
  have h := inv_le_inv (K := QStar) zero_lt_one (le_add_of_nonneg_right (x := (𝟙 : QStar)) (omegaHaarDepthRate_nonneg q hq hp n))
  rw [inv_one] at h
  exact h

theorem omegaHaarResolventFactor_sq_le (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (n : TreeN) :
    omegaHaarResolventFactor q n * omegaHaarResolventFactor q n ≤ 𝟙 := by
  have h := mul_le_mul_of_nonneg_left (omegaHaarResolventFactor_nonneg q hq hp n) (omegaHaarResolventFactor_le_one q hq hp n)
  rw [mul_one] at h
  exact le_trans h (omegaHaarResolventFactor_le_one q hq hp n)

def omegaHaarResolvent {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : OmegaHaarCompletion q hq → OmegaHaarCompletion q hq :=
  omegaHaarCompletedMultiplier hq (omegaHaarResolventFactor q) (omegaHaarResolventFactor_sq_le q hq hp)

theorem omegaHaarResolvent_finite_inverse {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) :
    FinPot.Eqv (omegaHaarLevelMultiplier (omegaHaarResolventFactor q) (p.add (omegaHaarSpectralPot p))) p := by
  intro w
  change omegaHaarResolventFactor q (Word.depth w) * (p.fn w + omegaHaarWordRate q w * p.fn w) = p.fn w
  rw [← omegaHaarDepthRate_word q w]
  let d := omegaHaarDepthRate q (Word.depth w)
  change inv (𝟙+d) * (p.fn w + d*p.fn w) = p.fn w
  have he : p.fn w + d*p.fn w = (𝟙+d)*p.fn w := by rw [right_distrib,one_mul]
  rw [he, ← mul_assoc (inv (𝟙+d)) (𝟙+d) (p.fn w),
    LocalStar.inv_mul_self (ne_zero_of_pos (omegaHaarResolventDen_pos q hq hp (Word.depth w))),one_mul]

theorem omegaHaarResolvent_inverse_finite {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) :
    FinPot.Eqv ((omegaHaarLevelMultiplier (omegaHaarResolventFactor q) p).add
      (omegaHaarSpectralPot (omegaHaarLevelMultiplier (omegaHaarResolventFactor q) p))) p := by
  intro w
  change omegaHaarResolventFactor q (Word.depth w) * p.fn w +
    omegaHaarWordRate q w * (omegaHaarResolventFactor q (Word.depth w) * p.fn w) = p.fn w
  rw [← omegaHaarDepthRate_word q w]
  let d := omegaHaarDepthRate q (Word.depth w)
  change inv (𝟙+d) * p.fn w + d*(inv (𝟙+d)*p.fn w) = p.fn w
  have he : inv (𝟙+d) * p.fn w + d*(inv (𝟙+d)*p.fn w) = (𝟙+d)*(inv (𝟙+d)*p.fn w) := by rw [right_distrib,one_mul]
  rw [he, ← mul_assoc (𝟙+d) (inv (𝟙+d)) (p.fn w),
    LocalStar.mul_inv_self (ne_zero_of_pos (omegaHaarResolventDen_pos q hq hp (Word.depth w))),one_mul]

theorem omegaHaarResolvent_finite_embed {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) :
    omegaHaarResolvent hq hp (Energy.embed (omegaHaarWeightedForm q hq) (p.add (omegaHaarSpectralPot p))) =
      Energy.embed (omegaHaarWeightedForm q hq) p := by
  unfold omegaHaarResolvent
  rw [omegaHaarCompletedMultiplier_embed]
  exact (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr (omegaHaarResolvent_finite_inverse hq hp p)

theorem omegaHaarResolvent_symmetric {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq) :
    cpair (omegaHaarResolvent hq hp x) y = cpair x (omegaHaarResolvent hq hp y) :=
  omegaHaarCompletedMultiplier_symmetric hq _ _ x y

theorem omegaCompletionFiniteTests_separate {q : TreeN} (Q : PosForm q)
    (x y : Comp Q)
    (h : ∀ p : FinPot q, cpair x (Energy.embed Q p) =
      cpair y (Energy.embed Q p)) : x = y := by
  revert h
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      intro h
      apply Energy.eq_of_cdist2_eq_zero
      change cnorm2 (cls (MC.sub X Y)) = 𝟘
      apply cnorm2_eq_zero_of_orth
      intro p
      rw [← Comp.sub_cls]
      unfold Comp.sub
      rw [cpair_add_left, cpair_neg_left,
        (show cpair (cls X) (Energy.embed Q p) = cpair (cls Y) (Energy.embed Q p) from h p), add_neg_cancel]

theorem omegaHaarResolvent_injective {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : Function.Injective (omegaHaarResolvent hq hp) := by
  intro x y h
  apply omegaCompletionFiniteTests_separate (omegaHaarWeightedForm q hq) x y
  intro p
  have he := congrArg (fun t : OmegaHaarCompletion q hq => cpair t
    (Energy.embed (omegaHaarWeightedForm q hq) (p.add (omegaHaarSpectralPot p)))) h
  change cpair (omegaHaarResolvent hq hp x) (Energy.embed (omegaHaarWeightedForm q hq) (p.add (omegaHaarSpectralPot p))) =
    cpair (omegaHaarResolvent hq hp y) (Energy.embed (omegaHaarWeightedForm q hq) (p.add (omegaHaarSpectralPot p))) at he
  have hx := (omegaHaarResolvent_symmetric hq hp x
    (Energy.embed (omegaHaarWeightedForm q hq) (p.add (omegaHaarSpectralPot p)))).symm.trans
    (he.trans (omegaHaarResolvent_symmetric hq hp y _))
  rw [omegaHaarResolvent_finite_embed hq hp p] at hx
  exact hx

theorem omegaHaarResolvent_balanced {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : OmegaHaarCompletion q hq)
    (hx : OmegaHaarTrackedBoundary q hq x) : OmegaHaarTrackedBoundary q hq (omegaHaarResolvent hq hp x) :=
  omegaHaarCompletedMultiplier_balanced hq _ _ x hx

end Rootless
end LocalStar
