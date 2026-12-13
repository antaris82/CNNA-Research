import Rootless_Global.G434CylinderCompletionFaithfulness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def OmegaHaarFiniteBalanced {q : TreeN} (u : FinPot q) : Prop :=
  ∀ n, omegaCylinderLevelMean q n (omegaCylinderLevelRestrict q (TreeN.succ n) u.fn) = fun _ => 𝟘

theorem omegaHaarFiniteBalanced_congr {q : TreeN} {u v : FinPot q}
    (h : FinPot.Eqv u v) (hu : OmegaHaarFiniteBalanced u) : OmegaHaarFiniteBalanced v := by
  intro n
  have he : omegaCylinderLevelRestrict q (TreeN.succ n) v.fn = omegaCylinderLevelRestrict q (TreeN.succ n) u.fn := by
    funext w
    exact (h w.val).symm
  rw [he]
  exact hu n

theorem omegaHaarFiniteBalanced_zero (q : TreeN) : OmegaHaarFiniteBalanced (FinPot.zero : FinPot q) :=
  fun n => omegaCylinderLevelMean_zero q n

theorem omegaHaarFiniteBalanced_add {q : TreeN} (u v : FinPot q)
    (hu : OmegaHaarFiniteBalanced u) (hv : OmegaHaarFiniteBalanced v) : OmegaHaarFiniteBalanced (u.add v) := by
  intro n
  change omegaCylinderLevelMean q n (fun w => omegaCylinderLevelRestrict q (TreeN.succ n) u.fn w +
    omegaCylinderLevelRestrict q (TreeN.succ n) v.fn w) = fun _ => 𝟘
  rw [omegaCylinderLevelMean_add q n, hu n, hv n]
  funext w
  exact add_zero _

theorem omegaHaarWordPot_level_above {q n m : TreeN} (C : OmegaLevelHaarCode q n)
    (h : TreeN.PathLT n m) : omegaCylinderLevelRestrict q m (omegaHaarWordPot C).fn = fun _ => 𝟘 := by
  funext w
  apply omegaHaarWordPot_vanishFrom C
  rw [w.property]
  exact TreeN.succ_le_of_lt h

theorem omegaHaarWordPot_level_step_top {q n : TreeN} (C : OmegaLevelHaarCode q n)
    (d : OmegaCylinderLevelData q (TreeN.succ n)) (hd : omegaCylinderLevelMean q n d = fun _ => 𝟘) :
    omegaCylinderLevelRestrict q (TreeN.succ n) (omegaHaarWordPot (.step C d hd)).fn = d := by
  funext w
  change (omegaHaarWordPot C).fn w.val + omegaCylinderLevelExtend q (TreeN.succ n) d w.val = d w
  rw [omegaHaarWordPot_vanishFrom C w.val (by rw [w.property]; exact TreeN.le_refl _), zero_add]
  unfold omegaCylinderLevelExtend
  cases w with
  | mk w hw => rw [dite_eq_left hw]

theorem omegaHaarWordPot_level_step_lower {q n m : TreeN} (C : OmegaLevelHaarCode q n)
    (d : OmegaCylinderLevelData q (TreeN.succ n)) (hd : omegaCylinderLevelMean q n d = fun _ => 𝟘)
    (hm : TreeN.PathLE m n) :
    omegaCylinderLevelRestrict q m (omegaHaarWordPot (.step C d hd)).fn = omegaCylinderLevelRestrict q m (omegaHaarWordPot C).fn := by
  funext w
  change (omegaHaarWordPot C).fn w.val + omegaCylinderLevelExtend q (TreeN.succ n) d w.val = (omegaHaarWordPot C).fn w.val
  have hn : Word.depth w.val ≠ TreeN.succ n := by
    rw [w.property]
    exact TreeN.ne_of_lt (TreeN.lt_succ_of_le hm)
  unfold omegaCylinderLevelExtend
  rw [dite_eq_right hn, add_zero]

theorem omegaHaarWordPot_balanced {q n : TreeN} (C : OmegaLevelHaarCode q n) :
    OmegaHaarFiniteBalanced (omegaHaarWordPot C) := by
  induction C with
  | base a =>
    intro m
    rw [omegaHaarWordPot_level_above (.base a) (TreeN.zero_lt_succ m)]
    exact omegaCylinderLevelMean_zero q m
  | @step n C d hd ih =>
    intro m
    cases TreeN.le_or_lt (TreeN.succ m) n with
    | inl hm =>
      rw [omegaHaarWordPot_level_step_lower C d hd hm]
      exact ih m
    | inr hm =>
      cases TreeN.lt_or_eq_or_gt n m with
      | inl hlt =>
        rw [omegaHaarWordPot_level_above (m := TreeN.succ m) (.step C d hd) (TreeN.PathLT.succ_lt UnitChild.only UnitChild.only hlt)]
        exact omegaCylinderLevelMean_zero q m
      | inr hh =>
        cases hh with
        | inl he =>
          subst m
          rw [omegaHaarWordPot_level_step_top C d hd]
          exact hd
        | inr hlt =>
          exact (TreeN.not_lt_of_le (TreeN.succ_le_of_lt hlt) hm).elim

def omegaHaarRecoverCode {q : TreeN} (u : FinPot q) (h : OmegaHaarFiniteBalanced u) :
    (n : TreeN) → OmegaLevelHaarCode q n
  | [] => .base (omegaCylinderLevelRestrict q TreeN.zero u.fn)
  | _ :: n => .step (omegaHaarRecoverCode u h n) (omegaCylinderLevelRestrict q (TreeN.succ n) u.fn) (h n)

theorem omegaHaarRecoverCode_level {q : TreeN} (u : FinPot q) (h : OmegaHaarFiniteBalanced u)
    (n m : TreeN) (hm : TreeN.PathLE m n) :
    omegaCylinderLevelRestrict q m (omegaHaarWordPot (omegaHaarRecoverCode u h n)).fn = omegaCylinderLevelRestrict q m u.fn := by
  induction n with
  | nil =>
    have he : m = TreeN.zero := TreeN.le_antisymm hm (TreeN.zero_le _)
    subst m
    exact omegaCylinderLevel_restrict_extend q TreeN.zero _
  | cons c n ih =>
    cases c
    change TreeN.PathLE m (TreeN.succ n) at hm
    cases TreeN.eq_or_lt_of_le hm with
    | inl he =>
      subst m
      exact omegaHaarWordPot_level_step_top (omegaHaarRecoverCode u h n) _ (h n)
    | inr hlt =>
      have hh : TreeN.PathLE m n := TreeN.le_of_lt_succ hlt
      change omegaCylinderLevelRestrict q m (omegaHaarWordPot (.step (omegaHaarRecoverCode u h n)
        (omegaCylinderLevelRestrict q (TreeN.succ n) u.fn) (h n))).fn = _
      rw [omegaHaarWordPot_level_step_lower _ _ _ hh]
      exact ih hh

theorem omegaHaarRecoverCode_exact {q : TreeN} (u : FinPot q) (h : OmegaHaarFiniteBalanced u) :
    FinPot.Eqv (omegaHaarWordPot (omegaHaarRecoverCode u h u.dep)) u := by
  intro w
  cases TreeN.le_or_lt (Word.depth w) u.dep with
  | inl hw =>
    exact congrArg (fun f : OmegaCylinderLevelData q (Word.depth w) => f ⟨w,rfl⟩)
      (omegaHaarRecoverCode_level u h u.dep (Word.depth w) hw)
  | inr hw =>
    have hh := TreeN.succ_le_of_lt hw
    rw [omegaHaarWordPot_vanishFrom (omegaHaarRecoverCode u h u.dep) w hh, u.vanishFrom w hh]

def omegaHaarRecoverCylinder {q : TreeN} (u : FinPot q) (h : OmegaHaarFiniteBalanced u) : OmegaFiniteCylinderCode q :=
  ⟨u.dep, omegaLevelHaarSynth (omegaHaarRecoverCode u h u.dep)⟩

theorem omegaHaarRecoverCylinder_exact {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u : FinPot q) (h : OmegaHaarFiniteBalanced u) : FinPot.Eqv (omegaCylinderCodePot hq (omegaHaarRecoverCylinder u h)) u := by
  change FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarAnalyze q hq u.dep
    (omegaLevelHaarSynth (omegaHaarRecoverCode u h u.dep)))) u
  rw [omegaLevelHaarAnalyze_synth]
  exact omegaHaarRecoverCode_exact u h

theorem omegaHaarFiniteBalanced_iff_image {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (u : FinPot q) :
    OmegaHaarFiniteBalanced u ↔ ∃ C : OmegaFiniteCylinderCode q, FinPot.Eqv (omegaCylinderCodePot hq C) u := by
  constructor
  · intro h
    exact ⟨omegaHaarRecoverCylinder u h,omegaHaarRecoverCylinder_exact hq u h⟩
  · intro h
    obtain ⟨C,hC⟩ := h
    exact omegaHaarFiniteBalanced_congr hC (omegaHaarWordPot_balanced (omegaLevelHaarAnalyze q hq C.depth C.data))

end Rootless
end LocalStar
