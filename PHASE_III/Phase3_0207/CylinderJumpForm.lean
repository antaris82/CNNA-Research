import Rootless_Global.G723HaarJumpGradientGeometry
import Rootless_Global.G605HaarResponseIndicatorMatrix
-- CL-35 (claim 3fad769547dc48c5a1f33f8c591dcf79): accepted candidate CylinderJumpForm.lean, body verbatim.

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

private def cl35Fold {q n : TreeN} (L : List (Word (Child q))) (F : Word (Child q) → QStar) :
    OmegaCylinderLevelData q n :=
  fun w => sumL L (fun x => F x * LocalStar.pt x w.val)

private theorem cl35_fold_all (q n : TreeN) (F : Word (Child q) → QStar) :
    cl35Fold (n := n) (omegaSectorWords q n) F = omegaCylinderLevelRestrict q n F := by
  funext w
  have hm := omegaSectorWords_complete q w.val
  rw [w.property] at hm
  change sumL (omegaSectorWords q n) (fun x => F x * LocalStar.pt x w.val) = F w.val
  exact (sumL_congr (fun x _ => by rw [pt_comm])).trans
    (sumL_mul_pt (omegaSectorWords_nodup q n) hm F)

private theorem cl35_energy_zero_left (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (g : OmegaCylinderLevelData q n) : r165CylinderEnergy q hq n (fun _ => 𝟘) g = 𝟘 := by
  have h := r166CylinderEnergy_scale q n hq 𝟘 𝟙 (fun _ => 𝟘) g
  have hf : (fun _ : OmegaCylinderLevel q n => (𝟘 : QStar)*𝟘) = fun _ => 𝟘 := funext fun _ => zero_mul _
  have hg : (fun w => (𝟙 : QStar) * g w) = g := funext fun _ => one_mul _
  rw [hf,hg,zero_mul,zero_mul] at h
  exact h

private theorem cl35_indicator_pt (q n : TreeN) (x : Word (Child q)) (w : OmegaCylinderLevel q n) :
    r166CylinderIndicator q n x w = LocalStar.pt x w.val := by
  change r165WordSpike x 𝟙 w.val = LocalStar.pt x w.val
  by_cases h : w.val = x
  · rw [r165WordSpike_at _ _ _ h,h,pt_self]
  · rw [r165WordSpike_off _ _ _ h,pt_ne h]

private theorem cl35_energy_fold (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (L : List (Word (Child q))) (F : Word (Child q) → QStar) (g : OmegaCylinderLevelData q n) :
    r165CylinderEnergy q hq n (cl35Fold L F) g =
      sumL L (fun x => F x * r165CylinderEnergy q hq n (r166CylinderIndicator q n x) g) := by
  induction L with
  | nil => exact cl35_energy_zero_left q n hq g
  | cons x L ih =>
    have h : cl35Fold (n := n) (x::L) F =
        fun w => F x * r166CylinderIndicator q n x w + cl35Fold L F w := by
      funext w
      rw [cl35_indicator_pt]
      rfl
    rw [h,r166CylinderEnergy_add_left q n hq (fun w => F x * r166CylinderIndicator q n x w) (cl35Fold L F) g,ih]
    have hs := r166CylinderEnergy_scale q n hq (F x) 𝟙 (r166CylinderIndicator q n x) g
    rw [mul_one] at hs
    have hg : (fun w => (𝟙 : QStar) * g w) = g := funext fun _ => one_mul _
    rw [hg] at hs
    rw [hs]
    rfl

theorem cl35_indicator_expansion (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (F G : Word (Child q) → QStar) :
    r165CylinderEnergy q hq n (omegaCylinderLevelRestrict q n F) (omegaCylinderLevelRestrict q n G) =
      sumL (omegaSectorWords q n) (fun a =>
        sumL (omegaSectorWords q n) (fun b => r166IndicatorMatrix q hq n a b * (F a * G b))) := by
  let L := omegaSectorWords q n
  rw [← cl35_fold_all q n F, ← cl35_fold_all q n G, cl35_energy_fold]
  apply sumL_congr
  intro a _
  rw [r166CylinderEnergy_comm, cl35_energy_fold, ← sumL_mul_left]
  apply sumL_congr
  intro b _
  unfold r166IndicatorMatrix
  rw [r166CylinderEnergy_comm q n hq (r166CylinderIndicator q n b) (r166CylinderIndicator q n a)]
  simp only [mul_assoc,mul_comm]

private theorem cl35_energy_const_right (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q n) (a : QStar) :
    r165CylinderEnergy q hq n f (fun _ => a) = 𝟘 := by
  induction n with
  | nil => exact r165CylinderEnergy_base q hq f _
  | cons c n ih =>
    cases c
    have hm : omegaCylinderLevelMean q n (fun _ => a) =
        (fun _ => a : OmegaCylinderLevelData q n) := by
      have hh := omegaCylinderLevelMean_restrict q n (fun _ => a)
      rw [show omegaCylinderMean q (fun _ => a) = fun _ => a from by
        funext w
        unfold omegaCylinderMean
        rw [LocalStar.sumC_const,← mul_assoc,inv_mul_cancel' (ne_zero_of_pos hq),one_mul]] at hh
      exact hh
    have hd : omegaCylinderLevelDetail q n (fun _ => a) = fun _ => 𝟘 := by
      unfold omegaCylinderLevelDetail
      rw [hm]
      funext w
      obtain ⟨w, hw⟩ := w
      cases w with
      | nil => cases hw
      | cons c v =>
        have hv : Word.depth v = n := congrArg List.tail hw
        change a + -omegaCylinderLevelExtend q n (fun _ => a) v = 𝟘
        unfold omegaCylinderLevelExtend
        rw [dite_eq_left hv,add_neg_cancel]
    change r165CylinderEnergy q hq (TreeN.succ n) f (fun _ => a) = 𝟘
    rw [r165CylinderEnergy_step q n hq f (fun _ => a),hm,hd,ih (omegaCylinderLevelMean q n f)]
    unfold omegaCylinderLevelPair omegaCylinderPair
    rw [← omegaSectorWords_sum]
    have hz : sumL (omegaSectorWords q (TreeN.succ n)) (fun w =>
        omegaCylinderLevelExtend q (TreeN.succ n) (omegaCylinderLevelDetail q n f) w *
        omegaCylinderLevelExtend q (TreeN.succ n) (fun _ => 𝟘) w) = 𝟘 := by
      apply sumL_eq_zero
      intro w hw
      have he := omegaSectorWords_depth q (TreeN.succ n) w hw
      have hzero : omegaCylinderLevelExtend q (TreeN.succ n) (fun _ => 𝟘) w = 𝟘 := by
        unfold omegaCylinderLevelExtend
        rw [dite_eq_left he]
      rw [hzero,mul_zero]
    rw [hz,mul_zero,mul_zero,add_zero]

theorem cl35_indicator_rowsum_zero (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : Word (Child q)) :
    sumL (omegaSectorWords q n) (fun b => r166IndicatorMatrix q hq n a b) = 𝟘 := by
  have h := cl35_energy_fold q n hq (omegaSectorWords q n) (fun _ => 𝟙) (r166CylinderIndicator q n a)
  rw [cl35_fold_all,r166CylinderEnergy_comm] at h
  change r165CylinderEnergy q hq n (r166CylinderIndicator q n a) (fun _ => 𝟙) = _ at h
  rw [cl35_energy_const_right q n hq _ 𝟙] at h
  refine Eq.trans ?_ h.symm
  apply sumL_congr
  intro b _
  rw [one_mul,r166IndicatorMatrix,r166CylinderEnergy_comm]

def cl35JumpWeight (q n : TreeN) (a b : Word (Child q)) : QStar :=
  (inv (omegaWordLevelCount q n) * inv (omegaWordLevelCount q n)) * r186JumpKernel a b

private theorem cl35_weight_symm (q n : TreeN) (a b : Word (Child q)) :
    cl35JumpWeight q n a b = cl35JumpWeight q n b a := by
  rw [cl35JumpWeight,cl35JumpWeight,r186JumpKernel_symm a b]

private theorem cl35_weight_off (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : Word (Child q)) (ha : Word.depth a = n) (hb : Word.depth b = n)
    (hne : a ≠ b) : r166IndicatorMatrix q hq n a b = -cl35JumpWeight q n a b := by
  rw [cl35JumpWeight,r166IndicatorMatrix_offDiagonal q n hq a b ha hb hne]
  unfold r186JumpKernel
  rw [ite_eq_right hne,mul_neg]

private theorem cl35_pair_as_one_sided (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (F G : Word (Child q) → QStar) :
    r165CylinderEnergy q hq n (omegaCylinderLevelRestrict q n F) (omegaCylinderLevelRestrict q n G) =
      sumL (omegaSectorWords q n) (fun a =>
        sumL (omegaSectorWords q n) (fun b => cl35JumpWeight q n a b * (F a * r186JumpGrad G a b))) := by
  rw [cl35_indicator_expansion]
  apply sumL_congr
  intro a ha
  calc
    _ = sumL (omegaSectorWords q n) (fun b =>
        r166IndicatorMatrix q hq n a b * (F a * (G b + -G a))) := by
      have hz : sumL (omegaSectorWords q n) (fun b => r166IndicatorMatrix q hq n a b * (F a * -G a)) = 𝟘 := by
        rw [sumL_mul_right,cl35_indicator_rowsum_zero q n hq a,zero_mul]
      have he : ∀ b : Word (Child q), r166IndicatorMatrix q hq n a b * (F a * (G b + -G a)) =
          r166IndicatorMatrix q hq n a b * (F a * G b) +
            r166IndicatorMatrix q hq n a b * (F a * -G a) := by
        intro b
        rw [left_distrib,left_distrib]
      simp only [he,sumL_add,hz,add_zero]
    _ = _ := by
      apply sumL_congr
      intro b hb
      by_cases h : a = b
      · subst b
        rw [r186JumpGrad_diagonal,add_neg_cancel,mul_zero,mul_zero,mul_zero]
      · rw [cl35_weight_off q n hq a b (omegaSectorWords_depth q n a ha) (omegaSectorWords_depth q n b hb) h,
            r186JumpGrad_skew G a b]
        unfold r186JumpGrad
        rw [neg_mul,mul_neg,mul_neg]

def cl35JumpForm (q n : TreeN) (F G : Word (Child q) → QStar) : QStar :=
  omegaHalfQ * sumL (omegaSectorWords q n) (fun a =>
    sumL (omegaSectorWords q n) (fun b =>
      cl35JumpWeight q n a b * (r186JumpGrad F a b * r186JumpGrad G a b)))

theorem cl35_jump_energy (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (F G : Word (Child q) → QStar) :
    r165CylinderEnergy q hq n (omegaCylinderLevelRestrict q n F) (omegaCylinderLevelRestrict q n G) =
      cl35JumpForm q n F G := by
  let L := omegaSectorWords q n
  let H := fun a b => cl35JumpWeight q n a b * (F a * r186JumpGrad G a b)
  have he : sumL L (fun a => sumL L (fun b =>
      cl35JumpWeight q n a b * (r186JumpGrad F a b * r186JumpGrad G a b))) =
      sumL L (fun a => sumL L (fun b => H a b + H b a)) := by
    apply sumL_congr
    intro a _
    apply sumL_congr
    intro b _
    dsimp only [H]
    rw [cl35_weight_symm q n b a, r186JumpGrad_skew G b a]
    unfold r186JumpGrad
    rw [right_distrib, left_distrib, neg_mul, mul_neg, mul_neg, mul_neg]
  rw [cl35_pair_as_one_sided]
  unfold cl35JumpForm
  rw [he]
  have hs : sumL L (fun a => sumL L (fun b => H a b + H b a)) =
      sumL L (fun a => sumL L (H a)) + sumL L (fun a => sumL L (H a)) := by
    simp only [sumL_add]
    conv => lhs; arg 2; rw [sumL_swap]
  rw [hs]
  let S := sumL L (fun a => sumL L (H a))
  change S = omegaHalfQ * (S + S)
  have he2 : (𝟙 + 𝟙 : QStar) * S = S+S := by rw [right_distrib,one_mul]
  rw [← he2, ← mul_assoc]
  have h2 : (𝟙 : QStar) + 𝟙 ≠ 𝟘 := ne_zero_of_pos (lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one))
  unfold omegaHalfQ
  rw [inv_mul_cancel' h2,one_mul]

private theorem cl35_weight_nonneg (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (a b : Word (Child q)) :
    𝟘 ≤ cl35JumpWeight q n a b := by
  unfold cl35JumpWeight
  apply mul_nonneg (mul_self_nonneg _)
  by_cases h : a = b
  · unfold r186JumpKernel
    rw [ite_eq_left h]
    exact TOField.le_refl _
  · have hh := r186JumpKernel_scaled a b h
    have hv : (𝟘 : QStar) < natCast q + 𝟙 := lt_trans hq (lt_add_of_pos_right zero_lt_one)
    have hnon : 𝟘 ≤ (natCast q + 𝟙) * r186JumpKernel a b := by
      rw [hh]
      have hh := add_le_add (mul_nonneg (le_of_lt hq) (mul_self_nonneg (omegaWordLevelCount q (r165CommonPrefixDepth a b)))) (le_of_lt (zero_lt_one (K := QStar)))
      rw [zero_add] at hh
      exact mul_nonneg hp hh
    have ht := mul_nonneg (le_of_lt (inv_pos hv)) hnon
    rw [← mul_assoc,inv_mul_cancel' (ne_zero_of_pos hv),one_mul] at ht
    exact ht

theorem cl35_normal_contraction (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (F : Word (Child q) → QStar) (C : QStar → QStar)
    (hC : ∀ a b, (C a + -C b)*(C a + -C b) ≤ (a + -b)*(a + -b)) :
    r165CylinderEnergy q hq n (omegaCylinderLevelRestrict q n (fun w => C (F w)))
        (omegaCylinderLevelRestrict q n (fun w => C (F w))) ≤
      r165CylinderEnergy q hq n (omegaCylinderLevelRestrict q n F) (omegaCylinderLevelRestrict q n F) := by
  rw [cl35_jump_energy,cl35_jump_energy]
  unfold cl35JumpForm
  apply TOField.mul_le_mul_of_nonneg_left omegaHalfQ_nonneg
  apply sumL_le
  intro a _
  apply sumL_le
  intro b _
  exact TOField.mul_le_mul_of_nonneg_left (cl35_weight_nonneg q n hq hp a b) (hC (F a) (F b))

theorem cl35_jump_energy_refines (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (F G : Word (Child q) → QStar) :
    cl35JumpForm q (TreeN.succ n) (omegaCylinderLiftOne F) (omegaCylinderLiftOne G) =
      cl35JumpForm q n F G := by
  rw [← cl35_jump_energy q _ hq, ← cl35_jump_energy q _ hq,
    ← omegaCylinderLevelLift_restrict, ← omegaCylinderLevelLift_restrict,
    r166CylinderEnergy_refine]

theorem cl35_abs_normal_contraction (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (F : Word (Child q) → QStar) (C : QStar → QStar)
    (hC : ∀ a b, abs (C a + -C b) ≤ abs (a + -b)) :
    cl35JumpForm q n (fun w => C (F w)) (fun w => C (F w)) ≤ cl35JumpForm q n F F := by
  rw [← cl35_jump_energy q n hq, ← cl35_jump_energy q n hq]
  apply cl35_normal_contraction q n hq hp F C
  intro a b
  let x := C a + -C b
  let y := a + -b
  have h₁ : abs x * abs x ≤ abs y * abs x := mul_le_mul_of_nonneg_right (abs_nonneg x) (hC a b)
  have h₂ : abs y * abs x ≤ abs y * abs y := mul_le_mul_of_nonneg_left (abs_nonneg y) (hC a b)
  change x*x ≤ y*y
  have hh : abs x * abs x ≤ abs y * abs y := le_trans h₁ h₂
  rwa [← abs_mul,← abs_mul,abs_of_zero_le (mul_self_nonneg x),abs_of_zero_le (mul_self_nonneg y)] at hh

theorem cl35_unit_clamp (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (F : Word (Child q) → QStar) :
    cl35JumpForm q n (fun w => Scalar.clampQ 𝟘 𝟙 (F w)) (fun w => Scalar.clampQ 𝟘 𝟙 (F w)) ≤
      cl35JumpForm q n F F :=
  cl35_abs_normal_contraction q n hq hp F _ (Scalar.abs_clampQ_sub (le_of_lt zero_lt_one))

end LocalStar.Rootless
