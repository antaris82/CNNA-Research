import NativePhaseComparisonDraft
import NativeCounterControlDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.PaperFSibling
open CNNA.PaperFPhaseComparison CNNA.PaperFCounterControl
namespace CNNA.PaperFSiblingPositive

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne

private theorem sub_positive {x y : F} (h : x < y) : (𝟘 : F) < y + -x := by
  rw [TreeR.lt_def,neg_zero,add_zero]
  exact h

private theorem sub_positive_rev {x y : F} (h : (𝟘 : F) < y + -x) : x < y := by
  rw [TreeR.lt_def,neg_zero,add_zero] at h
  exact h

private theorem gap_strict (b : TreeN) : gapRoot b < 𝟙 := by
  have hp : (𝟘 : F) < contrastRoot b := by
    rw [contrastRoot,← ofQ_zero]
    exact ofQ_lt_ofQ (c109_t_pos b)
  have he : (𝟘 : F) < 𝟙 + gapRoot b := by
    rw [add_comm]
    exact c109_pos_add (r84C_sqrtR_nonneg _) TreeR.zero_lt_one
  apply sub_positive_rev
  apply c109_pos_of_mul_pos he
  have hdiff : (𝟙 + -gapRoot b)*(𝟙 + gapRoot b) = 𝟙*𝟙 + -(gapRoot b*gapRoot b) := by
    rw [r67C_id2,neg_neg]
  rw [hdiff,one_mul,gapRoot_square,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  exact c109_pos_add (TreeR.le_of_lt hp) hp

theorem root_pair_order (b : TreeN) : (𝟘 : F) ≤ collectiveRoot b ∧ collectiveRoot b < contrastRoot b := by
  have hp : (𝟘 : F) < contrastRoot b := by
    rw [contrastRoot,← ofQ_zero]
    exact ofQ_lt_ofQ (c109_t_pos b)
  have hl := TreeR.mul_lt_mul_of_pos_left hp (gap_strict b)
  rw [mul_one] at hl
  exact ⟨c109_mul_nonneg (TreeR.le_of_lt hp) (r84C_sqrtR_nonneg _),hl⟩

private theorem root_contrast_lt_one (b : TreeN) : contrastRoot b < 𝟙 := by
  have hp : (𝟘 : F) < contrastRoot b := by
    rw [contrastRoot,← ofQ_zero]
    exact ofQ_lt_ofQ (c109_t_pos b)
  have hl := TreeR.add_lt_add_right (contrastRoot b) hp
  rw [zero_add] at hl
  exact TreeR.lt_of_lt_of_le hl (c109_le_of_sub_nonneg (gapRoot_bound b))

theorem contrast_root_lt_cos (b : TreeN) : contrastRoot b < (mode (contrastRoot b)).1 := by
  let t := contrastRoot b
  let a := (mode t).1
  have hp : (𝟘 : F) < t := by
    unfold t contrastRoot
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (c109_t_pos b)
  have ha : (𝟘 : F) ≤ a := r84C_sqrtR_nonneg (𝟙 + -(t*t))
  have hx : t*t < t := by
    have hh := TreeR.mul_lt_mul_of_pos_left hp (root_contrast_lt_one b)
    rw [mul_one] at hh
    exact hh
  have hy : t*t+t*t < 𝟙 := by
    have hl := TreeR.add_lt_add_right (t*t) hx
    have hr := TreeR.add_le_add_left t (TreeR.le_of_lt hx)
    exact TreeR.lt_of_lt_of_le hl (TreeR.le_trans hr (c109_le_of_sub_nonneg (gapRoot_bound b)))
  have ha2 : a*a = 𝟙 + -(t*t) := r84C_sqrtR_square _ (contrastRoot_bound b)
  apply sub_positive_rev
  apply c109_pos_of_mul_pos (c109_pos_add ha hp)
  have hdiff : (a + -t)*(a + t) = a*a + -(t*t) := by
    rw [r67C_id2,neg_neg]
  change 𝟘 < (a + -t)*(a + t)
  rw [hdiff,ha2,add_assoc,← neg_add]
  exact sub_positive hy

theorem cos_pair_order (b : TreeN) :
    (mode (contrastRoot b)).1 ≤ (mode (collectiveRoot b)).1 := by
  obtain ⟨hs,hst⟩ := root_pair_order b
  apply r67C_le_of_sq_le _ _ (r84C_sqrtR_nonneg (𝟙 + -(collectiveRoot b*collectiveRoot b)))
  have h1 := c109_sub_nonneg_of_le (c109_sq_le_sq hs (TreeR.le_of_lt hst))
  have h2 := TreeR.add_le_add_right (-(contrastRoot b*contrastRoot b)) h1
  rw [zero_add,add_right_comm,add_neg_cancel,zero_add] at h2
  unfold mode
  dsimp only
  rw [r84C_sqrtR_square _ (contrastRoot_bound b),r84C_sqrtR_square _ (collectiveRoot_bound b)]
  exact TreeR.add_le_add_left _ h2

theorem ratio_sector (b : TreeN) :
    (𝟘 : F) < (ratio b).2 ∧ (ratio b).2 < (ratio b).1 := by
  let t := contrastRoot b
  let u := collectiveRoot b
  let a := (mode t).1
  let d := (mode u).1
  obtain ⟨hu,hut⟩ := root_pair_order b
  have ht : (𝟘 : F) < t := TreeR.lt_of_le_of_lt hu hut
  have hta : t < a := contrast_root_lt_cos b
  have had : a ≤ d := cos_pair_order b
  have ha := TreeR.lt_trans ht hta
  have hd := TreeR.lt_of_lt_of_le ha had
  have h1 : a*u < t*d := by
    have hl := TreeR.mul_lt_mul_of_pos_left ha hut
    rw [mul_comm a (contrastRoot b)] at hl
    exact TreeR.lt_of_lt_of_le hl (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) had)
  have h2 : t*d < a*d := by
    rw [mul_comm t d,mul_comm a d]
    exact TreeR.mul_lt_mul_of_pos_left hd hta
  have h3 := TreeR.add_le_add_right (-(a*u)) (c109_mul_nonneg (TreeR.le_of_lt ha) hu)
  rw [zero_add,add_neg_cancel] at h3
  have h4 := TreeR.add_le_add_left (t*d) h3
  rw [add_zero] at h4
  have h5 := TreeR.add_le_add_left (a*d) (c109_mul_nonneg (TreeR.le_of_lt ht) hu)
  rw [add_zero] at h5
  change (𝟘 : F) < t*d + a*(-u) ∧ t*d + a*(-u) < a*d + -(t*(-u))
  rw [mul_neg,mul_neg,neg_neg]
  exact ⟨sub_positive h1,TreeR.lt_of_lt_of_le (TreeR.lt_of_le_of_lt h4 h2) h5⟩

private theorem square_im_pos (z : C) (hx : (𝟘 : F) < z.1) (hy : (𝟘 : F) < z.2) :
    (𝟘 : F) < (csq z).2 :=
  c109_pos_add (TreeR.le_of_lt (TreeR.mul_pos hy hx)) (TreeR.mul_pos hx hy)

theorem siblingPhase_positive (b : TreeN) : (𝟘 : F) < (siblingPhase b).2 := by
  obtain ⟨hy,hxy⟩ := ratio_sector b
  have hx := TreeR.lt_trans hy hxy
  have hr : (𝟘 : F) < (csq (ratio b)).1 := by
    change 𝟘 < (ratio b).1*(ratio b).1 + -((ratio b).2*(ratio b).2)
    rw [r67C_id2,neg_neg]
    exact TreeR.mul_pos (sub_positive hxy) (c109_pos_add (TreeR.le_of_lt hx) hy)
  exact square_im_pos _ hr (square_im_pos _ hx hy)

theorem sibling_mean_every_arity (b : TreeN) :
    TreeR.ConvergesTo (prefixMean (fun k => responseWeight (r240Powers (siblingPhase b) k))) c109Half :=
  fixed_rotation_mean _ (siblingPhase_unit b) (Or.inr (siblingPhase_positive b))

theorem sibling_no_universal_recovery (b : TreeN) :
    ¬ (∀ a, r173RotationUnit a → ConvergesTo (leftSum b a (siblingPhase b)) (responseWeight a)) := by
  rw [fixed_all_inputs_iff _ _ (siblingPhase_unit b)]
  intro he
  have hw := siblingPhase_unit b
  let z := siblingPhase b
  have hx := congrArg Prod.fst he
  change z.1*z.1 + -(z.2*z.2) = 𝟙 at hx
  change z.1*z.1 + z.2*z.2 = 𝟙 at hw
  have hneg := add_left_cancel (hx.trans hw.symm)
  have hp := TreeR.mul_pos (siblingPhase_positive b) (siblingPhase_positive b)
  have hlt : 𝟘 < z.2*z.2 + z.2*z.2 := c109_pos_add (TreeR.le_of_lt hp) hp
  have hzero : z.2*z.2 + z.2*z.2 = 𝟘 := by
    exact (congrArg (fun x : F => z.2*z.2 + x) hneg.symm).trans (add_neg_cancel _)
  rw [hzero] at hlt
  exact TreeR.lt_irrefl _ hlt

end CNNA.PaperFSiblingPositive
