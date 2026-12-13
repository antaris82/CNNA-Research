module

public import LocalStar.TwoStarSchur

@[expose] public section

/-!
# D15. Growth commutators `C₁₀`, `C₂₀`, `C₁₂` on the union carrier

On the one carrier `UV b` (two adjacent stars at `v` and `w = c :: v`):

* `C10 c = [K₁, K₀]`, `C20 c = [K₂, K₀]`, `C12 c = [K₁, K₂]`.

All three are skew-symmetric (`C10_skew`, `C20_skew`, `C12_skew`).  Exact nonvanishing:

* for every arity with a witnessed child `c` (`b ≥ 1`): `C10_entry` (`C₁₀(c::c::v, v) = 1`) and
  `C20_entry` (`C₂₀(c::c::v, v) = −b/(b+1)`), hence `C10_nonzero`, `C20_nonzero`;
* `C12_entry`: for a second child `e ≠ c`, `C₁₂(c::c::v, e::v) = −1/(b+1)`;
* `C12_zero_one`: for `b = 1`, `C₁₂ = 0` identically (the exceptional commuting pair);
* `C12_nonzero_iff`: `C₁₂ ≠ 0` **iff** `1 < b` in the intrinsic path order (`TreeN.PathLT`);
  the order hypothesis is therefore necessary and sufficient.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-- `C₁₀ = [K₁, K₀]`. -/
def C10 (c : Child b) : UOp b := ucomm (K1 c) K0

/-- `C₂₀ = [K₂, K₀]`. -/
def C20 (c : Child b) : UOp b := ucomm (K2 c) K0

/-- `C₁₂ = [K₁, K₂]`. -/
def C12 (c : Child b) : UOp b := ucomm (K1 c) (K2 c)

theorem C10_skew (c : Child b) : UIsSkew (C10 c) := ucomm_skew (K1_symm c) K0_symm
theorem C20_skew (c : Child b) : UIsSkew (C20 c) := ucomm_skew (K2_symm c) K0_symm
theorem C12_skew (c : Child b) : UIsSkew (C12 c) := ucomm_skew (K1_symm c) (K2_symm c)

/-! ## Auxiliary facts -/

theorem K0_ml (d : Child b) : K0 (UV.mid d) UV.left = -𝟙 := lapMat_leaf_center d

theorem K0_ll : K0 (b := b) UV.left UV.left = natCast b := lapMat_center_center

/-- A witnessed child forces a positive arity. -/
theorem child_pos : {b : TreeN} → Child b → TreeN.PathLT TreeN.zero b
  | [], c => (Child.zero_empty c).elim
  | u :: b', _ => TreeN.PathLT.zero_lt u b'

/-- A witnessed child: the arity is one, or larger than one. -/
theorem child_cases : {b : TreeN} → Child b → b = TreeN.one ∨ TreeN.PathLT TreeN.one b
  | [], c => (Child.zero_empty c).elim
  | [u], _ => Or.inl (by cases u; rfl)
  | u :: u' :: b', _ => Or.inr (TreeN.PathLT.succ_lt UnitChild.only u (TreeN.PathLT.zero_lt u' b'))

/-- With `1 < b`, there is a child different from any given child. -/
theorem exists_other (c : Child b) (h : TreeN.PathLT TreeN.one b) : ∃ e : Child b, e ≠ c := by
  have h0 : TreeN.PathLT TreeN.zero b := TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) h
  match Child.decEq c (Child.first h0) with
  | isTrue hc => exact ⟨Child.second h, fun e => Child.first_ne_second h0 h (hc.symm.trans e.symm)⟩
  | isFalse hc => exact ⟨Child.first h0, fun e => hc e.symm⟩

theorem inv_ne_zero' {x : QStar} (hx : x ≠ 𝟘) : inv x ≠ 𝟘 := fun h => by
  have e := mul_inv_self hx
  rw [h, mul_zero] at e
  exact one_ne_zero' e.symm

theorem inv_pivot_ne_zero (c : Child b) : inv (pivot c) ≠ 𝟘 := inv_ne_zero' (pivot_ne_zero c)

theorem umul_expand (X Y : UOp b) (x y : UV b) : umul X Y x y =
    X x UV.left * Y UV.left y + sumC b (fun d => X x (UV.mid d) * Y (UV.mid d) y) +
      sumC b (fun d => X x (UV.right d) * Y (UV.right d) y) := rfl

/-! ## `C₁₀` and `C₂₀` -/

theorem umul_K0_right (X : UOp b) (d : Child b) (y : UV b) : umul K0 X (UV.right d) y = 𝟘 :=
  sumU_eq_zero fun z => by rw [K0_right_row, zero_mul]

/-- **`C₁₀(c::c::v, v) = 1`.** -/
theorem C10_entry (c : Child b) : C10 c (UV.right c) UV.left = 𝟙 := by
  show umul (K1 c) K0 (UV.right c) UV.left + -umul K0 (K1 c) (UV.right c) UV.left = 𝟙
  rw [umul_K0_right, neg_zero, add_zero, umul_expand, K1_rl, zero_mul, zero_add]
  have h1 : sumC b (fun d => K1 c (UV.right c) (UV.mid d) * K0 (UV.mid d) UV.left) = 𝟙 := by
    rw [sumC_congr (g := fun d => delta c 𝟙 d)
      (fun d => by rw [K1_rm, K0_ml, neg_mul_neg, mul_one]), sumC_delta]
  have h2 : sumC b (fun d => K1 c (UV.right c) (UV.right d) * K0 (UV.right d) UV.left) = 𝟘 :=
    sumC_eq_zero fun d => by rw [K0_right_row, mul_zero]
  rw [h1, h2, add_zero]

theorem C10_nonzero (c : Child b) : ∃ x y, C10 c x y ≠ 𝟘 :=
  ⟨UV.right c, UV.left, by rw [C10_entry]; exact one_ne_zero'⟩

/-- **`C₂₀(c::c::v, v) = −(1/(b+1)) · b`.** -/
theorem C20_entry (c : Child b) :
    C20 c (UV.right c) UV.left = -(inv (natCast (TreeN.succ b)) * natCast b) := by
  show umul (K2 c) K0 (UV.right c) UV.left + -umul K0 (K2 c) (UV.right c) UV.left = _
  rw [umul_K0_right, neg_zero, add_zero, umul_expand, K2_right_left, K0_ll, pivot_eq, neg_mul]
  have h1 : sumC b (fun d => K2 c (UV.right c) (UV.mid d) * K0 (UV.mid d) UV.left) = 𝟘 :=
    sumC_eq_zero fun d => by rw [K2_right_mid, zero_mul]
  have h2 : sumC b (fun d => K2 c (UV.right c) (UV.right d) * K0 (UV.right d) UV.left) = 𝟘 :=
    sumC_eq_zero fun d => by rw [K0_right_row, mul_zero]
  rw [h1, h2, add_zero, add_zero]

theorem C20_nonzero (c : Child b) : ∃ x y, C20 c x y ≠ 𝟘 := by
  refine ⟨UV.right c, UV.left, ?_⟩
  rw [C20_entry]
  intro h
  have h' : inv (natCast (K := QStar) (TreeN.succ b)) * natCast b = 𝟘 := by
    rw [← neg_neg (inv (natCast (K := QStar) (TreeN.succ b)) * natCast b), h, neg_zero]
  exact mul_ne_zero' (inv_ne_zero' (natCast_succ_ne_zero b))
    (natCast_ne_zero_of_pos (child_pos c)) h'

/-! ## `C₁₂` -/

/-- **`C₁₂(c::c::v, e::v) = −1/(b+1)`** for a second child `e ≠ c`. -/
theorem C12_entry {c e : Child b} (he : e ≠ c) :
    C12 c (UV.right c) (UV.mid e) = -inv (natCast (TreeN.succ b)) := by
  show umul (K1 c) (K2 c) (UV.right c) (UV.mid e) + -umul (K2 c) (K1 c) (UV.right c) (UV.mid e) = _
  have a1 : umul (K1 c) (K2 c) (UV.right c) (UV.mid e) = 𝟘 := by
    rw [umul_expand, K1_rl, zero_mul, zero_add]
    have h1 : sumC b (fun d => K1 c (UV.right c) (UV.mid d) * K2 c (UV.mid d) (UV.mid e)) = 𝟘 := by
      rw [sumC_congr (g := fun d => -(delta c 𝟙 d * K2 c (UV.mid d) (UV.mid e)))
        (fun d => by rw [K1_rm, neg_mul]), sumC_neg,
        sumC_delta_mul c (fun d => K2 c (UV.mid d) (UV.mid e))]
      show -K2 c (shared c) (UV.mid e) = 𝟘
      rw [K2_row_shared, neg_zero]
    have h2 : sumC b (fun d => K1 c (UV.right c) (UV.right d) * K2 c (UV.right d) (UV.mid e)) = 𝟘 :=
      sumC_eq_zero fun d => by rw [K2_right_mid, mul_zero]
    rw [h1, h2, add_zero]
  have a2 : umul (K2 c) (K1 c) (UV.right c) (UV.mid e) = inv (pivot c) := by
    rw [umul_expand, K2_right_left, K1_lm, neg_mul_neg, mul_one]
    have h1 : sumC b (fun d => K2 c (UV.right c) (UV.mid d) * K1 c (UV.mid d) (UV.mid e)) = 𝟘 :=
      sumC_eq_zero fun d => by rw [K2_right_mid, zero_mul]
    have h2 : sumC b (fun d => K2 c (UV.right c) (UV.right d) * K1 c (UV.right d) (UV.mid e)) = 𝟘 :=
      sumC_eq_zero fun d => by rw [K1_rm, delta_ne 𝟙 he, neg_zero, mul_zero]
    rw [h1, h2, add_zero, add_zero]
  rw [a1, a2, zero_add, pivot_eq]

theorem C12_nonzero_of_lt (c : Child b) (h : TreeN.PathLT TreeN.one b) :
    ∃ x y, C12 c x y ≠ 𝟘 := by
  obtain ⟨e, he⟩ := exists_other c h
  refine ⟨UV.right c, UV.mid e, ?_⟩
  rw [C12_entry he]
  intro h0
  apply inv_ne_zero' (natCast_succ_ne_zero (K := QStar) b)
  rw [← neg_neg (inv (natCast (K := QStar) (TreeN.succ b))), h0, neg_zero]

/-! ## The exceptional commuting pair at `b = 1` -/

theorem natCast_one' : natCast (K := QStar) TreeN.one = 𝟙 := add_zero 𝟙

theorem sumC_one_child (c : Child TreeN.one) (f : Child TreeN.one → QStar) :
    sumC TreeN.one f = f c := by
  show sumC [] (fun i => f (Child.incl UnitChild.only i)) + f (Child.last UnitChild.only []) = f c
  rw [sumC_nil, zero_add, Child.one_unique c, Child.one_unique (Child.last UnitChild.only [])]

theorem umul_one (c : Child TreeN.one) (X Y : UOp TreeN.one) (x y : UV TreeN.one) :
    umul X Y x y = X x UV.left * Y UV.left y + X x (UV.mid c) * Y (UV.mid c) y +
      X x (UV.right c) * Y (UV.right c) y := by
  rw [umul_expand, sumC_one_child c, sumC_one_child c]

theorem K2_right_one (c : Child TreeN.one) (y : UV TreeN.one) :
    K2 c (UV.right c) y = -K2 c UV.left y := by
  have h : K2 c y UV.left * 𝟙 + K2 c y (UV.mid c) * 𝟙 + K2 c y (UV.right c) * 𝟙 = 𝟘 := by
    have h0 := uact_K2_const c 𝟙 y
    unfold uact sumU at h0
    rw [sumC_one_child c, sumC_one_child c] at h0
    exact h0
  have hw : K2 c y (UV.mid c) = 𝟘 := K2_col_shared c y
  rw [mul_one, mul_one, mul_one, hw, add_zero, K2_symm c y UV.left, K2_symm c y (UV.right c)] at h
  exact (neg_eq_of_add_eq_zero h).symm

theorem umul_K1_K2_one (c : Child TreeN.one) (x y : UV TreeN.one) :
    umul (K1 c) (K2 c) x y = K2 c x y := by
  rw [umul_one c, K2_right_one c y]
  have hw : K2 c (UV.mid c) y = 𝟘 := K2_row_shared c y
  rw [hw, mul_zero, add_zero, mul_neg]
  cases x with
  | left => rw [K1_ll, natCast_one', K1_lr, one_mul, zero_mul, neg_zero, add_zero]
  | mid d =>
    rw [Child.one_unique d, ← Child.one_unique c, K1_ml, K1_mr, delta_self, neg_mul,
      one_mul, neg_neg, neg_add_cancel]
    exact (K2_row_shared c y).symm
  | right d =>
    rw [Child.one_unique d, ← Child.one_unique c, K1_rl, K1_rr, delta_self, zero_mul, zero_add,
      one_mul, K2_right_one c y]

/-- **The exceptional commuting pair**: for `b = 1`, `C₁₂ = [K₁, K₂] = 0` identically. -/
theorem C12_zero_one (c : Child TreeN.one) : UIsZero (C12 c) := by
  intro x y
  show umul (K1 c) (K2 c) x y + -umul (K2 c) (K1 c) x y = 𝟘
  rw [umul_symm (K1_symm c) (K2_symm c) x y, umul_K1_K2_one, umul_K1_K2_one, K2_symm c y x,
    add_neg_cancel]

/-- **`C₁₂ ≠ 0` iff `1 < b`** (intrinsic path order), for every arity with a witnessed child. -/
theorem C12_nonzero_iff (c : Child b) : (∃ x y, C12 c x y ≠ 𝟘) ↔ TreeN.PathLT TreeN.one b := by
  constructor
  · intro hne
    cases child_cases c with
    | inl h =>
      subst h
      obtain ⟨x, y, hxy⟩ := hne
      exact absurd (C12_zero_one c x y) hxy
    | inr h => exact h
  · exact C12_nonzero_of_lt c

/-- **Summary for `b = 1`**: `C₁₀ ≠ 0`, `C₂₀ ≠ 0`, `C₁₂ = 0`. -/
theorem growth_comm_one (c : Child TreeN.one) :
    (∃ x y, C10 c x y ≠ 𝟘) ∧ (∃ x y, C20 c x y ≠ 𝟘) ∧ UIsZero (C12 c) :=
  ⟨C10_nonzero c, C20_nonzero c, C12_zero_one c⟩

/-- **Summary for `b ≥ 2`** (`1 < b`): all three commutators are nonzero. -/
theorem growth_comm_ge_two (c : Child b) (h : TreeN.PathLT TreeN.one b) :
    (∃ x y, C10 c x y ≠ 𝟘) ∧ (∃ x y, C20 c x y ≠ 𝟘) ∧ (∃ x y, C12 c x y ≠ 𝟘) :=
  ⟨C10_nonzero c, C20_nonzero c, C12_nonzero_of_lt c h⟩

end LocalStar
end
