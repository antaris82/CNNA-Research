import Rootless_Global.G466HaarRelativeAdjoint

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy Ground

def omegaHaarBalanceFn {q : TreeN} (f : Word (Child q) → QStar) : Word (Child q) → QStar
  | [] => f []
  | c::u => omegaCylinderDetail q f (c::u)

theorem omegaHaarBalanceFn_pos_eq {q n : TreeN} (f : Word (Child q) → QStar) (w : Word (Child q))
    (h : Word.depth w = TreeN.succ n) : omegaHaarBalanceFn f w = omegaCylinderDetail q f w := by
  cases w with
  | nil => exact (TreeN.succ_ne_zero n h.symm).elim
  | cons c u => rfl

theorem omegaHaarBalanceFn_vanish {q n : TreeN} (f : Word (Child q) → QStar)
    (h : VanishFrom f n) : VanishFrom (omegaHaarBalanceFn f) n := by
  intro w hw
  cases w with
  | nil => exact h [] hw
  | cons c u =>
    change f (c::u) + -omegaCylinderMean q f u = 𝟘
    have hz : FinSum.sumC q (fun d => f (d::u)) = 𝟘 := by
      apply LocalStar.sumC_eq_zero
      intro d
      exact h (d::u) hw
    unfold omegaCylinderMean
    rw [h (c::u) hw,hz,mul_zero,neg_zero,add_zero]

def omegaHaarBalancePot {q : TreeN} (p : FinPot q) : FinPot q where
  fn := omegaHaarBalanceFn p.fn
  supp := (Ground.Tfull q p.dep).verts
  vanish := by
    intro w hw
    apply omegaHaarBalanceFn_vanish p.fn p.vanishFrom w
    cases TreeN.le_or_lt (Word.depth w) p.dep with
    | inl h => exact (hw ((Ground.Tfull_mem p.dep w).mpr h)).elim
    | inr h => exact TreeN.succ_le_of_lt h

theorem omegaHaarBalancePot_balanced {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (p : FinPot q) :
    OmegaHaarFiniteBalanced (omegaHaarBalancePot p) := by
  intro n
  funext u
  refine (congrFun (omegaCylinderLevelMean_restrict q n (omegaHaarBalancePot p).fn) u).trans ?_
  change omegaCylinderMean q (omegaHaarBalancePot p).fn u.val = 𝟘
  unfold omegaCylinderMean
  have h : FinSum.sumC q (fun c => (omegaHaarBalancePot p).fn (c::u.val)) = 𝟘 :=
    omegaCylinderDetail_balanced q hq p.fn u.val
  rw [h,mul_zero]

theorem omegaHaarBalancePot_fixed {q : TreeN} (p : FinPot q) (h : OmegaHaarFiniteBalanced p) :
    FinPot.Eqv (omegaHaarBalancePot p) p := by
  intro w
  cases w with
  | nil => rfl
  | cons c u =>
    have he : omegaCylinderMean q p.fn u = 𝟘 :=
      (congrFun (omegaCylinderLevelMean_restrict q (Word.depth u) p.fn) ⟨u,rfl⟩).symm.trans
        (congrFun (h (Word.depth u)) ⟨u,rfl⟩)
    change p.fn (c::u) + -omegaCylinderMean q p.fn u = p.fn (c::u)
    rw [he,neg_zero,add_zero]

theorem omegaHaarBalancePot_idempotent {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (p : FinPot q) :
    FinPot.Eqv (omegaHaarBalancePot (omegaHaarBalancePot p)) (omegaHaarBalancePot p) :=
  omegaHaarBalancePot_fixed _ (omegaHaarBalancePot_balanced hq p)

theorem omegaHaarBalancePot_add {q : TreeN} (p r : FinPot q) :
    FinPot.Eqv (omegaHaarBalancePot (p.add r)) ((omegaHaarBalancePot p).add (omegaHaarBalancePot r)) := by
  intro w
  cases w with
  | nil => rfl
  | cons c u =>
    change p.fn (c::u) + r.fn (c::u) + -omegaCylinderMean q (fun x => p.fn x + r.fn x) u =
      (p.fn (c::u) + -omegaCylinderMean q p.fn u) + (r.fn (c::u) + -omegaCylinderMean q r.fn u)
    rw [congrFun (omegaCylinderMean_add q p.fn r.fn) u,neg_add]
    exact add_add_add_comm _ _ _ _

theorem omegaHaarBalancePot_neg {q : TreeN} (p : FinPot q) :
    FinPot.Eqv (omegaHaarBalancePot p.neg) (omegaHaarBalancePot p).neg := by
  intro w
  cases w with
  | nil => rfl
  | cons c u =>
    have h : omegaCylinderMean q p.neg.fn u = -omegaCylinderMean q p.fn u := by
      unfold omegaCylinderMean
      change inv (natCast q) * FinSum.sumC q (fun d => -p.fn (d::u)) = _
      rw [FinSum.sumC_neg q (fun d => p.fn (d::u)),mul_neg]
    change -p.fn (c::u) + -omegaCylinderMean q p.neg.fn u = -(p.fn (c::u) + -omegaCylinderMean q p.fn u)
    rw [h,neg_add]

theorem omegaHaarBalancePot_sub {q : TreeN} (p r : FinPot q) :
    FinPot.Eqv (omegaHaarBalancePot (p.sub r)) ((omegaHaarBalancePot p).sub (omegaHaarBalancePot r)) := by
  intro w
  exact (omegaHaarBalancePot_add p r.neg w).trans
    (congrArg (fun t : QStar => (omegaHaarBalancePot p).fn w + t) (omegaHaarBalancePot_neg r w))

theorem omegaHaarBalanceFn_level_bound (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) :
    omegaCylinderPair q n (omegaHaarBalanceFn f) (omegaHaarBalanceFn f) ≤ omegaCylinderPair q n f f := by
  cases n with
  | nil => exact TOField.le_refl _
  | cons c n =>
    cases c
    have he : omegaCylinderPair q (TreeN.succ n) (omegaHaarBalanceFn f) (omegaHaarBalanceFn f) =
        omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderDetail q f) :=
      omegaCylinderPair_eq_of_level q (TreeN.succ n) (omegaHaarBalanceFn f) (omegaHaarBalanceFn f)
        (omegaCylinderDetail q f) (omegaCylinderDetail q f) (omegaHaarBalanceFn_pos_eq f) (omegaHaarBalanceFn_pos_eq f)
    change omegaCylinderPair q (TreeN.succ n) (omegaHaarBalanceFn f) (omegaHaarBalanceFn f) ≤ omegaCylinderPair q (TreeN.succ n) f f
    rw [he,omegaCylinderHaar_norm_split q n hq f]
    rw [add_comm (omegaCylinderPair q n (omegaCylinderMean q f) (omegaCylinderMean q f))
      (omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderDetail q f))]
    exact le_add_of_nonneg_right (omegaCylinderPair_nonneg q n hq (omegaCylinderMean q f))

theorem omegaHaarLevelList_sum (q n : TreeN) (f : Word (Child q) → QStar) :
    sumL (Ground.levelL q n) f = omegaWordLevelSum q n f := by
  induction n generalizing f with
  | nil => exact add_zero (f [])
  | cons c n ih =>
    cases c
    change sumL (bindL Ground.kids (Ground.levelL q n)) f = omegaWordLevelSum q (TreeN.succ n) f
    rw [sumL_bindL,omegaWordLevelSum_succ_front]
    have h : sumL (Ground.levelL q n) (fun w => sumL (Ground.kids w) f) =
        sumL (Ground.levelL q n) (fun w => FinSum.sumC q (fun c => f (c::w))) := by
      apply sumL_congr
      intro w _
      exact Ground.sumL_kids w f
    rw [h]
    exact ih _

def omegaHaarBallPair (q n : TreeN) (f g : Word (Child q) → QStar) : QStar :=
  sumL (Ground.ballL q n) (fun w => (omegaSectorCylinderWeight q (Word.depth w) * f w) * g w)

theorem omegaHaarBallPair_step (q n : TreeN) (f g : Word (Child q) → QStar) :
    omegaHaarBallPair q (TreeN.succ n) f g = omegaHaarBallPair q n f g + omegaCylinderPair q (TreeN.succ n) f g := by
  let t := fun w : Word (Child q) => (omegaSectorCylinderWeight q (Word.depth w) * f w) * g w
  change sumL (appL (Ground.ballL q n) (Ground.levelL q (TreeN.succ n))) t =
    sumL (Ground.ballL q n) t + omegaCylinderPair q (TreeN.succ n) f g
  rw [sumL_appL]
  apply congrArg (fun v : QStar => sumL (Ground.ballL q n) t + v)
  have he : sumL (Ground.levelL q (TreeN.succ n)) t =
      sumL (Ground.levelL q (TreeN.succ n)) (fun w => omegaSectorCylinderWeight q (TreeN.succ n) * (f w * g w)) := by
    apply sumL_congr
    intro w hw
    dsimp only [t]
    rw [(Ground.mem_levelL (TreeN.succ n) w).mp hw,mul_assoc]
  rw [he,sumL_mul_left,omegaHaarLevelList_sum] <;> rfl

theorem omegaHaarBallPair_balance_le (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) :
    omegaHaarBallPair q n (omegaHaarBalanceFn f) (omegaHaarBalanceFn f) ≤ omegaHaarBallPair q n f f := by
  induction n with
  | nil => exact TOField.le_refl _
  | cons c n ih =>
    cases c
    change omegaHaarBallPair q (TreeN.succ n) (omegaHaarBalanceFn f) (omegaHaarBalanceFn f) ≤ omegaHaarBallPair q (TreeN.succ n) f f
    rw [omegaHaarBallPair_step q n (omegaHaarBalanceFn f) (omegaHaarBalanceFn f),omegaHaarBallPair_step q n f f]
    exact add_le_add ih (omegaHaarBalanceFn_level_bound q (TreeN.succ n) hq f)

theorem omegaHaarBalancePot_sq_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (p : FinPot q) :
    (omegaHaarWeightedForm q hq).sq (omegaHaarBalancePot p) ≤ (omegaHaarWeightedForm q hq).sq p := by
  change omegaHaarWeightedPair (omegaHaarBalancePot p) (omegaHaarBalancePot p) ≤ omegaHaarWeightedPair p p
  have hv : VanishFrom (omegaHaarBalancePot p).fn (TreeN.succ p.dep) :=
    omegaHaarBalanceFn_vanish p.fn p.vanishFrom
  rw [omegaHaarWeightedPair_on (omegaHaarBalancePot p) (omegaHaarBalancePot p) hv,omegaHaarWeightedPair_on p p p.vanishFrom]
  exact omegaHaarBallPair_balance_le q p.dep hq p.fn

end Rootless
end LocalStar
