import Bridge.EdgeCStar.OmegaEdgeRealCarrier
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open LocalStar LocalStar.Rootless Energy
open scoped InnerProductSpace

namespace CNNAComparison

noncomputable section

local notation "V" => OmegaRealHilbert
local notation "A" => V →L[ℝ] V
local notation "E" => OmegaRealEdge

def c1_parent_label : E ≃ E × TreeN where
    toFun e := ((omegaParent TreeN.zero e.1, omegaIncoming TreeN.zero e.1), e.2)
    invFun t := (omegaStep TreeN.zero t.1.1 t.1.2, t.2)
    left_inv := by
        rintro ⟨v, j⟩
        exact Prod.ext (omegaStep_parent _ v) rfl
    right_inv := by
        rintro ⟨⟨v, i⟩, j⟩
        exact Prod.ext (Prod.ext (omegaParent_step _ v i) (omegaIncoming_step _ v i)) rfl

private theorem squares (x : V) : HasSum (fun e => x e ^ 2) (‖x‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
    exact h

variable (w : TreeN → ℝ) (hw : HasSum (fun j => w j ^ 2) 1)

private def outgoing (x : V) (e : E) := x (c1_parent_label e).1 * w e.2

include hw in
private theorem outgoing_sum (x : V) : HasSum (fun e => outgoing w x e ^ 2) (‖x‖ ^ 2) := by
    have hx := squares x
    have hs := hx.mul hw (hx.summable.mul_of_nonneg hw.summable
        (fun _ => sq_nonneg _) (fun _ => sq_nonneg _))
    rw [mul_one] at hs
    apply (c1_parent_label.hasSum_iff.mpr hs).congr_fun
    intro e
    exact mul_pow _ _ 2

private def shiftVector (hw : HasSum (fun j => w j ^ 2) 1) (x : V) : V := by
    refine ⟨outgoing w x, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr ?_⟩
    convert (outgoing_sum w hw x).summable using 1
    funext e
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem shifted_norm (x : V) : ‖shiftVector w hw x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (squares (shiftVector w hw x)).unique (outgoing_sum w hw x)

def c1_shift (hw : HasSum (fun j => w j ^ 2) 1) : A :=
    let L : V →ₗ[ℝ] V := {
        toFun := shiftVector w hw
        map_add' := by
            intro x y
            apply lp.ext
            funext e
            exact add_mul (x (c1_parent_label e).1) (y (c1_parent_label e).1) (w e.2)
        map_smul' := by
            intro r x
            apply lp.ext
            funext e
            exact mul_assoc r (x (c1_parent_label e).1) (w e.2)
    }
    L.mkContinuous 1 (fun x => (shifted_norm w hw x).le.trans (one_mul ‖x‖).symm.le)

theorem c1_shift_isometry (x : V) : ‖c1_shift w hw x‖ = ‖x‖ := shifted_norm w hw x

theorem c1_shift_at_child (x : V) (e : E) (j : TreeN) :
    c1_shift w hw x (omegaStep TreeN.zero e.1 e.2, j) = x e * w j := by
    change x (c1_parent_label (c1_parent_label.symm (e, j))).1 * w j = _
    rw [Equiv.apply_symm_apply]

include hw in
theorem c1_weight_bound {a b : TreeN} (hab : a ≠ b) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ j, |w j| ≤ c := by
    let d := min (w a ^ 2) (w b ^ 2)
    have hd : 0 < d := lt_min (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
    refine ⟨Real.sqrt (1 - d), Real.sqrt_nonneg _, (Real.sqrt_lt' zero_lt_one).mpr (by linarith), ?_⟩
    intro j
    have hh (i : TreeN) (hne : j ≠ i) : w j ^ 2 + w i ^ 2 ≤ 1 := by
        have h := hw.summable.sum_le_tsum ({j, i} : Finset TreeN) (fun k _ => sq_nonneg _)
        rw [hw.tsum_eq, Finset.sum_pair hne] at h
        exact h
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    by_cases h : j = a
    · subst j
      linarith [hh b hab, show d ≤ w b ^ 2 from min_le_right _ _]
    · linarith [hh a h, show d ≤ w a ^ 2 from min_le_left _ _]

private theorem no_fixed_square (x : V) (hx : c1_shift w hw (c1_shift w hw x) = x)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (h : ∀ j, |w j| ≤ c) : x = 0 := by
    let S := c1_shift w hw
    have hu (z : V) (e : E) : |S z e| ≤ |z (c1_parent_label e).1| * c := by
        change |z (c1_parent_label e).1 * w e.2| ≤ _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
    have hbound (n : ℕ) (e : E) : |x e| ≤ ‖x‖ * (c * c) ^ n := by
        induction n generalizing e with
        | zero =>
            rw [pow_zero, mul_one, ← Real.norm_eq_abs]
            exact lp.norm_apply_le_norm (by norm_num) x e
        | succ n ih =>
            calc
                |x e| = |S (S x) e| := congrArg (fun y : V => |y e|) hx.symm
                _ ≤ |S x (c1_parent_label e).1| * c := hu _ _
                _ ≤ (‖x‖ * (c * c) ^ n * c) * c := by
                    apply mul_le_mul_of_nonneg_right _ hc
                    exact (hu _ _).trans (mul_le_mul_of_nonneg_right (ih _) hc)
                _ = _ := by rw [pow_succ, mul_assoc, mul_assoc]
    have hlt : c * c < 1 := by nlinarith
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hc hc) hlt).const_mul ‖x‖
    rw [mul_zero] at hlim
    apply lp.ext
    funext e
    have ht := ge_of_tendsto hlim (Filter.Eventually.of_forall (fun n => hbound n e))
    exact abs_eq_zero.mp (le_antisymm ht (abs_nonneg _))

def c1_generator (hw : HasSum (fun j => w j ^ 2) 1) : A := c1_shift w hw - star (c1_shift w hw)

theorem c1_generator_skew : star (c1_generator w hw) = -c1_generator w hw := by
    unfold c1_generator
    rw [star_sub (c1_shift w hw) (star (c1_shift w hw)), star_star, neg_sub]

theorem c1_generator_bound : ‖c1_generator w hw‖ ≤ 2 := by
    have hu : ‖c1_shift w hw‖ ≤ 1 :=
        (c1_shift w hw).opNorm_le_bound zero_le_one (fun x => by rw [c1_shift_isometry, one_mul])
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star (c1_shift w hw)]
    linarith

theorem c1_generator_injective {a b : TreeN} (hab : a ≠ b) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    Function.Injective (c1_generator w hw) := by
    let S := c1_shift w hw
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change S x - star S x = 0 at hx
    have he := sub_eq_zero.mp hx
    have hin : ⟪S (S x), x⟫_ℝ = ‖x‖ ^ 2 := by
        rw [← S.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← he,
            real_inner_self_eq_norm_sq, c1_shift_isometry]
    have hf : S (S x) = x := by
        apply sub_eq_zero.mp
        apply norm_eq_zero.mp
        apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
        rw [norm_sub_sq_real, hin]
        change ‖c1_shift w hw (c1_shift w hw x)‖ ^ 2 - _ + _ = _
        rw [c1_shift_isometry, c1_shift_isometry]
        ring
    obtain ⟨c, hc, hc', h⟩ := c1_weight_bound w hw hab ha hb
    exact no_fixed_square w hw x hf hc hc' h

end

end CNNAComparison
