import Phase3_0201.FoilO6AveragedWindow

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "X" => ffLateralOut
local notation "W" => ffO6WeightedWindow
local notation "K" => ffO6WeightedWindowBracket
local notation "C" => FFO6WindowCore
local notation "nC" => ffO6LadderCount
local notation "η" => ffO6WindowReciprocal

def ffO6TaperGain (r : F) (m j : TreeN) : F :=
    ((nC m + -nC j)*nC (s j))*η m*r

def ffO6TaperWeight (r : F) (m j : TreeN) : F := r84C_sqrtR (ffO6TaperGain r m j)

private theorem ff_o6_taper_count_succ (m : TreeN) : nC (s m) = 𝟙+nC m := by
    change ofQ ((𝟙 : QStar)+natCast m) = _
    rw [ofQ_add,ofQ_one]
    rfl

private theorem ff_o6_taper_count_zero : nC o = 𝟘 := ofQ_zero

private theorem ff_o6_taper_count_le (j m : TreeN) (h : TreeN.PathLE j m) : nC j ≤ nC m := by
    apply TreeR.ofQ_le_ofQ
    rcases TreeN.lt_or_eq_or_gt j m with hl | he | hg
    · exact TOField.le_of_lt (TOField.natCast_lt hl)
    · rw [he]; exact TOField.le_refl _
    · exact False.elim (TreeN.not_lt_of_le h hg)

private theorem ff_o6_taper_mul_nonneg (a b : F) (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a*b := by
    have h := TreeR.mul_le_mul_of_nonneg_left hb ha
    rw [mul_zero,mul_comm b a] at h
    exact h

theorem ff_o6_taper_weight_square (r : F) (hr : 𝟘 ≤ r) (m j : TreeN)
    (hj : TreeN.PathLT j m) :
    ffO6TaperWeight r m j * ffO6TaperWeight r m j = ffO6TaperGain r m j := by
    unfold ffO6TaperWeight
    apply r84C_sqrtR_square
    have h := TreeR.add_le_add_right (-nC j) (ff_o6_taper_count_le j m (TreeN.le_of_lt hj))
    rw [add_neg_cancel] at h
    have hm := TreeN.lt_of_le_of_lt (TreeN.zero_le j) hj
    have hη : (𝟘 : F) ≤ η m := by
        change ofQ (𝟘 : QStar) ≤ ofQ (inv (natCast m : QStar))
        exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos hm)))
    have hn := ff_o6_taper_count_le o (s j) (TreeN.zero_le _)
    rw [ff_o6_taper_count_zero] at hn
    exact ff_o6_taper_mul_nonneg _ _ (ff_o6_taper_mul_nonneg _ _ (ff_o6_taper_mul_nonneg _ _ h hn) hη) hr

theorem ff_o6_taper_gain_first (r : F) (m : TreeN) (hm : TreeN.PathLT o m) :
    ffO6TaperGain r m o = r := by
    unfold ffO6TaperGain
    rw [ff_o6_taper_count_succ,ff_o6_taper_count_zero,add_zero,neg_zero,add_zero,mul_one,
        mul_comm (nC m) (η m),ff_o6_window_reciprocal_count m hm,one_mul]

theorem ff_o6_taper_gain_last (r : F) (j : TreeN) :
    ffO6TaperGain r (s j) j = r := by
    unfold ffO6TaperGain
    have h : nC (s j) + -nC j = 𝟙 := by
      rw [ff_o6_taper_count_succ,add_assoc,add_neg_cancel,add_zero]
    rw [h,one_mul,mul_comm (nC (s j)) (η (s j)),
        ff_o6_window_reciprocal_count (s j) (TreeN.zero_lt_succ j),one_mul]

private theorem ff_o6_taper_diff_sum (a b : F) : a + -(b+b) = (a+-b)+-b := by
    rw [neg_add,add_assoc]

private theorem ff_o6_taper_diff_products (d t : F) :
    d*(𝟙+t)+-((d+𝟙)*t) = d+-t := by
    rw [left_distrib,mul_one,right_distrib,one_mul,neg_add,← add_assoc,add_assoc d,
        add_neg_cancel,add_zero]

theorem ff_o6_taper_gain_difference (r : F) (m j : TreeN) (hm : TreeN.PathLT o m) :
    ffO6TaperGain r m (s j) + -ffO6TaperGain r m j =
        r + -(η m*(nC (s j)+nC (s j))*r) := by
    unfold ffO6TaperGain
    rw [← neg_mul,← right_distrib,← neg_mul,← right_distrib]
    rw [ff_o6_taper_count_succ (s j)]
    have h : nC m + -nC j = (nC m + -nC (s j))+𝟙 := by
      rw [ff_o6_taper_count_succ j,neg_add,add_comm (-𝟙) (-nC j),
          ← add_assoc (nC m),add_assoc (nC m + -nC j),neg_add_cancel,add_zero]
    rw [h,ff_o6_taper_diff_products,← ff_o6_taper_diff_sum]
    rw [right_distrib,neg_mul,right_distrib,neg_mul,mul_comm (nC m) (η m),
        ff_o6_window_reciprocal_count m hm,one_mul,mul_comm (nC (s j)+nC (s j)) (η m)]

private theorem ff_o6_taper_diff_scale (p : N) (x : H p) (a b : F) :
    D p (S p a x) (S p b x) = S p (a+-b) x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

private theorem ff_o6_taper_up (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m j : TreeN) (h : TreeN.PathLT j m) :
    W p g w false m (X p g j) = S p (w j) (X p g (s j)) :=
    ff_o6_window_inside p g w false m j h

private theorem ff_o6_taper_down (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m j : TreeN) (h : TreeN.PathLT j m) :
    W p g w true m (X p g (s j)) = S p (w j) (X p g j) :=
    ff_o6_window_inside p g w true m j h

theorem ff_o6_taper_bracket_first (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) :
    K p g (ffO6TaperWeight r m) m (X p g o) = S p r (X p g o) := by
    unfold ffO6WeightedWindowBracket
    rw [ff_o6_taper_up p g _ m o hm,ff_o6_weighted_window_scale,ff_o6_taper_down p g _ m o hm,
        omegaHaarCompletion_scale_mul,ff_o6_window_lower_first,ff_o6_window_zero,
        ← omegaHaarCompletion_scale_zero p (X p g o),ff_o6_taper_diff_scale,neg_zero,add_zero,
        ff_o6_taper_weight_square r hr m o hm,ff_o6_taper_gain_first r m hm]

theorem ff_o6_taper_bracket_inside_succ (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hm : TreeN.PathLT (s j) m) :
    K p g (ffO6TaperWeight r m) m (X p g (s j)) =
        S p (r + -(η m*(nC (s j)+nC (s j))*r)) (X p g (s j)) := by
    have hj := TreeN.lt_trans (TreeN.lt_succ_self j) hm
    unfold ffO6WeightedWindowBracket
    rw [ff_o6_taper_up p g _ m (s j) hm,ff_o6_weighted_window_scale,
        ff_o6_taper_down p g _ m (s j) hm,omegaHaarCompletion_scale_mul,
        ff_o6_taper_down p g _ m j hj,ff_o6_weighted_window_scale,
        ff_o6_taper_up p g _ m j hj,omegaHaarCompletion_scale_mul,ff_o6_taper_diff_scale,
        ff_o6_taper_weight_square r hr m (s j) hm,ff_o6_taper_weight_square r hr m j hj,
        ff_o6_taper_gain_difference r m j (TreeN.lt_of_le_of_lt (TreeN.zero_le j) hj)]

theorem ff_o6_taper_bracket_last (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (j : TreeN) :
    K p g (ffO6TaperWeight r (s j)) (s j) (X p g (s j)) = S p (-r) (X p g (s j)) := by
    have hj := TreeN.lt_succ_self j
    have hu : W p g (ffO6TaperWeight r (s j)) false (s j) (X p g (s j)) = Z p :=
        ff_o6_window_outside p g _ false _ _ (TreeN.le_refl _)
    unfold ffO6WeightedWindowBracket
    rw [hu,ff_o6_window_zero,ff_o6_taper_down p g _ (s j) j hj,ff_o6_weighted_window_scale,
        ff_o6_taper_up p g _ (s j) j hj,omegaHaarCompletion_scale_mul,
        ← omegaHaarCompletion_scale_zero p (X p g (s j)),ff_o6_taper_diff_scale,zero_add,
        ff_o6_taper_weight_square r hr (s j) j hj,ff_o6_taper_gain_last]

private theorem ff_o6_taper_bracket_range (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m : TreeN) (x : H p) :
    C p g (s m) (K p g w m x) := by
    have h (u v : H p) : D p u v = A p u (S p (-𝟙) v) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    unfold ffO6WeightedWindowBracket
    rw [h]
    exact FFO6WindowCore.add (ff_o6_weighted_window_range p g w true m _)
        (FFO6WindowCore.scale _ (ff_o6_weighted_window_range p g w false m _))

theorem ff_o6_taper_single_bracket_equals_mean (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (x : H p) :
    K p g (ffO6TaperWeight r (s m)) (s m) x = ffO6WindowMean p g r (s m) x := by
    apply ff_o6_core_ext p g (s (s m))
    · exact ff_o6_taper_bracket_range p g _ _ _
    · exact FFO6WindowCore.scale _ (ff_o6_window_sum_range p g r (s m) x)
    · intro j hj
      rw [← ff_o6_window_bracket_symmetric]
      rcases TreeN.lt_or_eq_or_gt j (s m) with hlt | he | hgt
      · cases j with
        | nil =>
            change B p (K p g (ffO6TaperWeight r (s m)) (s m) (X p g o)) x =
                B p (X p g o) (ffO6WindowMean p g r (s m) x)
            rw [ff_o6_taper_bracket_first p g r hr _ (TreeN.zero_lt_succ m),
                ff_o6_window_mean_read_inside p g r hr _ o (TreeN.zero_lt_succ m) (TreeN.zero_le _),
                ff_o6_taper_count_zero,add_zero,mul_zero,zero_mul,neg_zero,add_zero,
                omegaHaarCompletion_pair_scale_left]
        | cons h j =>
            cases h
            have hh : TreeN.PathLT (s j) (s m) := hlt
            change B p (K p g (ffO6TaperWeight r (s m)) (s m) (X p g (s j))) x =
                B p (X p g (s j)) (ffO6WindowMean p g r (s m) x)
            rw [ff_o6_taper_bracket_inside_succ p g r hr _ j hh,
                ff_o6_window_mean_read_inside p g r hr _ _ (TreeN.zero_lt_succ m) (TreeN.le_of_lt hh),
                omegaHaarCompletion_pair_scale_left]
      · subst j
        rw [ff_o6_taper_bracket_last p g r hr m,
            ff_o6_window_mean_read_edge p g r hr _ (TreeN.zero_lt_succ m),
            omegaHaarCompletion_pair_scale_left]
      · exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt_succ hj) hgt)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_taper_weight_square
#print axioms LocalStar.Rootless.ff_o6_taper_gain_first
#print axioms LocalStar.Rootless.ff_o6_taper_gain_last
#print axioms LocalStar.Rootless.ff_o6_taper_gain_difference
#print axioms LocalStar.Rootless.ff_o6_taper_bracket_first
#print axioms LocalStar.Rootless.ff_o6_taper_bracket_inside_succ
#print axioms LocalStar.Rootless.ff_o6_taper_bracket_last

#print axioms LocalStar.Rootless.ff_o6_taper_single_bracket_equals_mean
