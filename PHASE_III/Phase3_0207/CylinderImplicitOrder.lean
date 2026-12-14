import Rootless_Global.G721HaarImplicitDynamics
import Rootless_Global.G605HaarResponseIndicatorMatrix
-- CL-35 (claim 3fad769547dc48c5a1f33f8c591dcf79): accepted candidate CylinderImplicitOrder.lean, body verbatim.

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

open Energy FTree Ground

private theorem cl35_add_nonnegative {a b : QStar} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a+b := by
  have hh := add_le_add ha hb
  rwa [zero_add] at hh

private theorem cl35Lift_cons (q n : TreeN) (f : OmegaCylinderLevelData q n)
    (w : OmegaCylinderLevel q (TreeN.succ n)) :
    ∃ v : OmegaCylinderLevel q n, omegaCylinderLevelLift q n f w = f v := by
  obtain ⟨w, hw⟩ := w
  cases w with
  | nil => cases hw
  | cons c v =>
    have hv : Word.depth v = n := congrArg List.tail hw
    exact ⟨⟨v,hv⟩, by
      change omegaCylinderLevelExtend q n f v = f ⟨v,hv⟩
      unfold omegaCylinderLevelExtend
      rw [dite_eq_left hv]⟩

private theorem cl35Lift_add (q n : TreeN) (f g : OmegaCylinderLevelData q n) :
    omegaCylinderLevelLift q n (fun w => f w + g w) =
      fun w => omegaCylinderLevelLift q n f w + omegaCylinderLevelLift q n g w := by
  unfold omegaCylinderLevelLift
  rw [omegaCylinderLevelExtend_add]
  rfl

private theorem cl35Lift_nonneg (q n : TreeN) (f : OmegaCylinderLevelData q n)
    (hf : ∀ w, 𝟘 ≤ f w) (w : OmegaCylinderLevel q (TreeN.succ n)) :
    𝟘 ≤ omegaCylinderLevelLift q n f w := by
  obtain ⟨v,h⟩ := cl35Lift_cons q n f w
  rw [h]
  exact hf v

private theorem cl35Mean_nonneg (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q (TreeN.succ n)) (hf : ∀ w, 𝟘 ≤ f w) (v : OmegaCylinderLevel q n) :
    𝟘 ≤ omegaCylinderLevelMean q n f v := by
  change 𝟘 ≤ inv (natCast q) * FinSum.sumC q (fun c =>
    omegaCylinderLevelExtend q (TreeN.succ n) f (c::v.val))
  apply mul_nonneg (le_of_lt (inv_pos hq))
  apply LocalStar.sumC_nonneg q _
  intro c
  have he : Word.depth (c::v.val) = TreeN.succ n := congrArg TreeN.succ v.property
  unfold omegaCylinderLevelExtend
  rw [dite_eq_left he]
  exact hf _

private theorem cl35Mean_const (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar) :
    omegaCylinderLevelMean q n (fun _ => a) = fun _ => a := by
  funext v
  change inv (natCast q) * FinSum.sumC q (fun c =>
    omegaCylinderLevelExtend q (TreeN.succ n) (fun _ => a) (c::v.val)) = a
  have hh : FinSum.sumC q (fun c => omegaCylinderLevelExtend q (TreeN.succ n) (fun _ => a) (c::v.val)) =
      FinSum.sumC q (fun _ => a) := by
    apply FinSum.sumC_congr
    intro c
    have he : Word.depth (c::v.val) = TreeN.succ n := congrArg TreeN.succ v.property
    unfold omegaCylinderLevelExtend
    rw [dite_eq_left he]
  rw [hh, LocalStar.sumC_const, ← mul_assoc, inv_mul_cancel' (ne_zero_of_pos hq), one_mul]

def cl35CylinderMultiplier (q : TreeN) (ρ : TreeN → QStar) :
    (n : TreeN) → OmegaCylinderLevelData q n → OmegaCylinderLevelData q n
  | [], f => fun w => ρ [] * f w
  | _::n, f => omegaCylinderLevelSynth q n (cl35CylinderMultiplier q ρ n (omegaCylinderLevelMean q n f))
      (fun w => ρ (TreeN.succ n) * omegaCylinderLevelDetail q n f w)

def cl35CylinderRemainder (q : TreeN) (ρ : TreeN → QStar) :
    (n : TreeN) → OmegaCylinderLevelData q n → OmegaCylinderLevelData q n
  | [], _ => fun _ => 𝟘
  | _::n, f =>
    let m := omegaCylinderLevelMean q n f
    omegaCylinderLevelLift q n (fun w => cl35CylinderRemainder q ρ n m w +
      (ρ n + -ρ (TreeN.succ n)) * m w)

theorem cl35_cylinder_mixture (q : TreeN) (ρ : TreeN → QStar) (n : TreeN)
    (f : OmegaCylinderLevelData q n) :
    cl35CylinderMultiplier q ρ n f =
      fun w => ρ n * f w + cl35CylinderRemainder q ρ n f w := by
  induction n with
  | nil =>
    funext w
    change ρ [] * f w = ρ [] * f w + 𝟘
    rw [add_zero]
  | cons c n ih =>
    cases c
    let m := omegaCylinderLevelMean q n f
    change omegaCylinderLevelSynth q n (cl35CylinderMultiplier q ρ n m)
      (fun w => ρ (TreeN.succ n) * omegaCylinderLevelDetail q n f w) = _
    rw [ih m]
    funext w
    let d := cl35CylinderRemainder q ρ n m
    let L := omegaCylinderLevelLift q n
    change L (fun v => ρ n * m v + d v) w +
        ρ (TreeN.succ n) * (f w + -L m w) =
      ρ (TreeN.succ n) * f w +
        L (fun v => d v + (ρ n + -ρ (TreeN.succ n)) * m v) w
    dsimp only [L]
    rw [cl35Lift_add q n (fun v => ρ n * m v) d,
      cl35Lift_add q n d (fun v => (ρ n + -ρ (TreeN.succ n)) * m v),
      r166LevelLift_scale,r166LevelLift_scale]
    dsimp only
    rw [left_distrib, mul_neg, right_distrib, neg_mul]
    simp only [add_assoc,add_left_comm,add_comm]

theorem cl35_remainder_nonneg (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (ρ : TreeN → QStar)
    (hm : ∀ n, ρ (TreeN.succ n) ≤ ρ n) (n : TreeN) (f : OmegaCylinderLevelData q n)
    (hf : ∀ w, 𝟘 ≤ f w) (w : OmegaCylinderLevel q n) :
    𝟘 ≤ cl35CylinderRemainder q ρ n f w := by
  induction n with
  | nil => exact TOField.le_refl _
  | cons c n ih =>
    cases c
    change 𝟘 ≤ omegaCylinderLevelLift q n (fun v =>
      cl35CylinderRemainder q ρ n (omegaCylinderLevelMean q n f) v +
        (ρ n + -ρ (TreeN.succ n)) * omegaCylinderLevelMean q n f v) w
    apply cl35Lift_nonneg
    intro v
    exact cl35_add_nonnegative
      (ih (omegaCylinderLevelMean q n f) (cl35Mean_nonneg q n hq f hf) v)
      (mul_nonneg (sub_nonneg_of_le (hm n)) (cl35Mean_nonneg q n hq f hf v))

theorem cl35_implicit_cylinder_const (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (ρ : TreeN → QStar) (n : TreeN) (a : QStar) :
    cl35CylinderMultiplier q ρ n (fun _ => a) = fun _ => ρ [] * a := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change omegaCylinderLevelSynth q n
      (cl35CylinderMultiplier q ρ n (omegaCylinderLevelMean q n (fun _ => a)))
      (fun w => ρ (TreeN.succ n) * omegaCylinderLevelDetail q n (fun _ => a) w) = _
    unfold omegaCylinderLevelDetail
    rw [cl35Mean_const q n hq a, ih]
    funext w
    obtain ⟨_,h₁⟩ := cl35Lift_cons q n (fun _ => a) w
    obtain ⟨_,h₂⟩ := cl35Lift_cons q n (fun _ => ρ [] * a) w
    change omegaCylinderLevelLift q n (fun _ => ρ [] * a) w +
        ρ (TreeN.succ n) * (a + -omegaCylinderLevelLift q n (fun _ => a) w) = _
    rw [h₁,h₂,add_neg_cancel,mul_zero,add_zero]

private theorem cl35Pot_level (q n : TreeN) (ρ : TreeN → QStar) (f : OmegaCylinderLevelData q n) :
    FinPot.Eqv (omegaCylinderLevelPot q n (fun w => ρ n * f w))
      (omegaHaarLevelMultiplier ρ (omegaCylinderLevelPot q n f)) := by
  intro w
  change omegaCylinderLevelExtend q n (fun v => ρ n * f v) w =
    ρ (Word.depth w) * omegaCylinderLevelExtend q n f w
  by_cases h : Word.depth w = n
  · rw [h,r166LevelExtend_scale]
  · unfold omegaCylinderLevelExtend
    rw [dite_eq_right h,dite_eq_right h,mul_zero]

theorem cl35_cylinder_multiplier_carrier (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (ρ : TreeN → QStar) (n : TreeN) (f : OmegaCylinderLevelData q n) :
    FinPot.Eqv (omegaCylinderCodePot hq ⟨n,cl35CylinderMultiplier q ρ n f⟩)
       (omegaHaarLevelMultiplier ρ (omegaCylinderCodePot hq ⟨n,f⟩)) := by
  induction n with
  | nil => exact cl35Pot_level q [] ρ f
  | cons c n ih =>
    cases c
    let m := omegaCylinderLevelMean q n f
    let d := omegaCylinderLevelDetail q n f
    let D : OmegaCylinderLevelData q (TreeN.succ n) := fun w => ρ (TreeN.succ n)*d w
    have hd : omegaCylinderLevelMean q n D = fun _ => 𝟘 := by
      dsimp only [D,d]
      rw [r166LevelMean_scale,omegaCylinderLevelMean_detail_zero q n hq f]
      funext w
      exact mul_zero _
    have ha := omegaCylinderLevelSynth_mean q n hq (cl35CylinderMultiplier q ρ n m) D hd
    have hb := omegaCylinderLevelSynth_detail q n hq (cl35CylinderMultiplier q ρ n m) D hd
    change FinPot.Eqv
      (omegaHaarWordPot (omegaLevelHaarAnalyze q hq (TreeN.succ n)
        (omegaCylinderLevelSynth q n (cl35CylinderMultiplier q ρ n m) D))) _
    intro w
    change (omegaCylinderCodePot hq ⟨n,omegaCylinderLevelMean q n (omegaCylinderLevelSynth q n (cl35CylinderMultiplier q ρ n m) D)⟩).fn w +
        (omegaCylinderLevelPot q (TreeN.succ n)
          (omegaCylinderLevelDetail q n (omegaCylinderLevelSynth q n (cl35CylinderMultiplier q ρ n m) D))).fn w =
      ρ (Word.depth w) * ((omegaCylinderCodePot hq ⟨n,m⟩).fn w + (omegaCylinderLevelPot q (TreeN.succ n) d).fn w)
    rw [ha,hb, ih m w, cl35Pot_level q (TreeN.succ n) ρ d w, left_distrib]
    rfl

theorem cl35_implicit_factor_decreases (t : QStar) (q : TreeN)
    (ht : 𝟘 ≤ t) (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (n : TreeN) : r186ImplicitFactor t q (TreeN.succ n) ≤ r186ImplicitFactor t q n := by
  unfold r186ImplicitFactor
  apply inv_le_inv (r186ImplicitDen_pos t q n ht hq hp)
  apply TOField.add_le_add_left
  apply TOField.mul_le_mul_of_nonneg_left ht
  cases n with
  | nil => exact omegaHaarDepthRate_nonneg q hq hp (TreeN.succ TreeN.zero)
  | cons u n =>
    cases u
    change (natCast q + -𝟙) * omegaWordLevelCount q n ≤
      (natCast q + -𝟙) * (natCast q * omegaWordLevelCount q n)
    apply TOField.mul_le_mul_of_nonneg_left hp
    have hq1 : (𝟙 : QStar) ≤ natCast q := le_of_sub_nonneg hp
    have hh := TOField.mul_le_mul_of_nonneg_right (le_of_lt (omegaCylinderLevelCount_pos q n hq)) hq1
    rwa [one_mul] at hh

def cl35ImplicitCylinder (q : TreeN) (t : QStar) := cl35CylinderMultiplier q (r186ImplicitFactor t q)

theorem cl35_implicit_nonnegative (q n : TreeN) (t : QStar) (ht : 𝟘 ≤ t)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (f : OmegaCylinderLevelData q n) (hf : ∀ w, 𝟘 ≤ f w) (w : OmegaCylinderLevel q n) :
    𝟘 ≤ cl35ImplicitCylinder q t n f w := by
  unfold cl35ImplicitCylinder
  rw [cl35_cylinder_mixture]
  exact cl35_add_nonnegative (mul_nonneg (r186Implicit_nonneg t q n ht hq hp) (hf w))
    (cl35_remainder_nonneg q hq _ (cl35_implicit_factor_decreases t q ht hq hp) n f hf w)

theorem cl35_implicit_preserves_constants (q n : TreeN) (t : QStar)
    (hq : (𝟘 : QStar) < natCast q) (a : QStar) :
    cl35ImplicitCylinder q t n (fun _ => a) = fun _ => a := by
  unfold cl35ImplicitCylinder
  rw [cl35_implicit_cylinder_const q hq]
  funext w
  change r186ImplicitFactor t q TreeN.zero * a = a
  rw [r186Implicit_constant, one_mul]

theorem cl35_implicit_carrier (q n : TreeN) (t : QStar) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q n) :
    FinPot.Eqv (omegaCylinderCodePot hq ⟨n,cl35ImplicitCylinder q t n f⟩)
       (omegaHaarLevelMultiplier (r186ImplicitFactor t q) (omegaCylinderCodePot hq ⟨n,f⟩)) :=
  cl35_cylinder_multiplier_carrier q hq (r186ImplicitFactor t q) n f

theorem cl35_cylinder_multiplier_refines (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (ρ : TreeN → QStar) (f : OmegaCylinderLevelData q n) :
    cl35CylinderMultiplier q ρ (TreeN.succ n) (omegaCylinderLevelLift q n f) =
      omegaCylinderLevelLift q n (cl35CylinderMultiplier q ρ n f) := by
  change omegaCylinderLevelSynth q n
    (cl35CylinderMultiplier q ρ n (omegaCylinderLevelMean q n (omegaCylinderLevelLift q n f)))
    (fun w => ρ (TreeN.succ n) *
      omegaCylinderLevelDetail q n (omegaCylinderLevelLift q n f) w) = _
  unfold omegaCylinderLevelDetail
  rw [omegaCylinderLevelMean_lift q n hq f]
  funext w
  change omegaCylinderLevelLift q n (cl35CylinderMultiplier q ρ n f) w +
      ρ (TreeN.succ n) * (omegaCylinderLevelLift q n f w + -omegaCylinderLevelLift q n f w) = _
  rw [add_neg_cancel,mul_zero,add_zero]

theorem cl35_completed_on_cylinders (q n : TreeN) (t : QStar) (ht : 𝟘 ≤ t)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (f : OmegaCylinderLevelData q n) :
    r186ImplicitStep t ht hq hp (Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq ⟨n,f⟩)) =
      Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq ⟨n,cl35ImplicitCylinder q t n f⟩) := by
  unfold r186ImplicitStep
  rw [omegaHaarCompletedMultiplier_embed]
  exact (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr
    (FinPot.Eqv.symm (cl35_implicit_carrier q n t hq f))

end LocalStar.Rootless
