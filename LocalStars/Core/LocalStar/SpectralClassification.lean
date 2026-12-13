module

public import LocalStar.Duality
public import LocalStar.ResponseAtlas

@[expose] public section

/-!
# Part I — complete spectral classification of the local DtN responses (Task 10 continuation)

All operators act on the common labelled carrier `LV b` (center `r` plus `b` children).  An
eigenvector equation is the pointwise identity `X f = λ f` (`IsEigen`).  No general spectral
theorem is used: every eigenspace is described exactly and the carrier is decomposed explicitly.

## Center retained, `R_A`, `k = |A| ≥ 1`

On the **retained carrier** `{r} ∪ A` (potentials vanishing at absent leaves, `RetSupp A`):

| eigenvalue | eigenspace | dimension |
|---|---|---|
| `0` | `span{κ_A}`, `κ_A = 1_{{r} ∪ A}` (constant potential) | `1` |
| `1` | `T_A = {f_r = 0, supp ⊆ A, Σ f = 0}` (`InT A`) | `k − 1` (basis `p_i = e_i − e_{i₀}`, `i ∈ A ∖ {i₀}`) |
| `k + 1` | `span{z_A}`, `z_A = 1_A − k e_r` (relative direction) | `1` |

(`respR_eig_kap`, `respR_eig_one_iff`, `respR_eig_top_iff`, `respR_ret_kernel_iff`,
`respR_eig_other`, `respR_decomp`, `respR_decomp_unique`).  On the **full zero-extended carrier**
the kernel acquires the `b − k` extra directions `e_j`, `j ∉ A` (`respR_eig_absent`,
`respR_kernel_full`), with `cnt(Aᶜ) + cnt A = b` (`cnt_compl_add`).

`k = 0`: `R_∅ = 0`; its only eigenvalue is `0`, on all `b + 1` directions (`respR_empty_spec`).

## Center eliminated, `P_A`, `k ≥ 1`

On the **retained child carrier** `A`: eigenvalue `0` on `span{1_A}` (dimension `1`) and eigenvalue
`1` on `T_A` (dimension `k − 1`); no other eigenvalue (`respP_eig_*`, `respP_decomp`,
`respP_decomp_unique`).  On the full carrier the kernel acquires the center direction and the
`b − k` absent leaves (`b − k + 1` extra zero directions).  `k = 1`: `T_A = 0` and `P_A = 0`
(`respP_single_spec`).

## Rank, kernel dimension, multiplicities, grounding

* rank `R_A = k` (explicit range basis, `ResponseAtlas`), kernel dimension on the full carrier
  `1 + (b − k)`; nonzero eigenvalues `1` (mult. `k − 1`) and `k + 1` (mult. `1`).
* rank `P_A = k − 1`, kernel dimension on the full carrier `1 + 1 + (b − k)`; nonzero eigenvalue
  `1` (mult. `k − 1`).
* Grounded `R_A` (center grounded): the child block is `diag(1_A)` (`respR_grounded_block`), so the
  grounded operator on the retained children is the identity — eigenvalue `1` with multiplicity
  `k`, no kernel (`respR_grounded_eig_iff`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Eigenvector equations -/

/-- The eigenvector equation `X f = λ f` on the labelled carrier. -/
def IsEigen (X : Op b) (lam : QStar) (f : LV b → QStar) : Prop := ∀ u, act X f u = lam * f u

/-- Potentials supported on the retained carrier `{r} ∪ A`. -/
def RetSupp (A : Child b → Bool) (f : LV b → QStar) : Prop := ∀ i, A i = false → f (LV.leaf i) = 𝟘

/-- The constant potential of the retained carrier, `κ_A = 1_{{r} ∪ A}`. -/
def kapR (A : Child b → Bool) : LV b → QStar
  | LV.center => 𝟙
  | LV.leaf i => ind (A i)

/-- The relative direction `z_A = 1_A − k e_r`. -/
def zR (A : Child b → Bool) : LV b → QStar
  | LV.center => -card b A
  | LV.leaf i => ind (A i)

/-- The complement selection. -/
def complSel (A : Child b → Bool) : Child b → Bool := fun i => !(A i)

/-- Selection with one child removed. -/
def removeSel (A : Child b → Bool) (i0 : Child b) : Child b → Bool := fun i => A i && !(single i0 i)

theorem ind_compl_add (p : Bool) : ind (K := QStar) (!p) + ind p = 𝟙 := by
  cases p
  · exact add_zero _
  · exact zero_add _

/-- `cnt(Aᶜ) + cnt(A) = b`: the absent leaves number `b − k`. -/
theorem cnt_compl_add (A : Child b → Bool) : cnt b (complSel A) + cnt b A = b := by
  apply natCast_injective (K := QStar)
  rw [natCast_add, ← sumC_ind, ← sumC_ind, ← sumC_add, ← sumC_one]
  exact sumC_congr fun i => ind_compl_add (A i)

theorem ind_remove (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) (i : Child b) :
    ind (K := QStar) (A i) = ind (removeSel A i0 i) + delta i0 𝟙 i := by
  cases Child.decEq i i0 with
  | isTrue e =>
    rw [e, delta_self]
    show ind (A i0) = ind (A i0 && !(single i0 i0)) + 𝟙
    rw [single_self, h0]
    exact (zero_add _).symm
  | isFalse n =>
    rw [delta_ne _ n, add_zero]
    show ind (A i) = ind (A i && !(single i0 i))
    rw [single_ne n]
    cases A i <;> rfl

/-- `cnt(A ∖ {i₀}) + 1 = cnt(A)` for `i₀ ∈ A`: the transverse basis has `k − 1` vectors. -/
theorem cnt_remove (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) :
    cnt b (removeSel A i0) + TreeN.one = cnt b A := by
  apply natCast_injective (K := QStar)
  rw [natCast_add, natCast_one, ← sumC_ind, ← sumC_ind, sumC_congr (ind_remove A h0), sumC_add,
    sumC_delta]

theorem removeSel_true {A : Child b → Bool} {i0 i : Child b} (h : removeSel A i0 i = true) :
    A i = true ∧ i ≠ i0 := by
  unfold removeSel at h
  cases hA : A i with
  | false => rw [hA] at h; exact nomatch h
  | true =>
    refine ⟨rfl, fun e => ?_⟩
    rw [hA, e, single_self] at h
    exact nomatch h

theorem removeSel_of {A : Child b → Bool} {i0 i : Child b} (hA : A i = true) (hi : i ≠ i0) :
    removeSel A i0 i = true := by
  show (A i && !(single i0 i)) = true
  rw [hA, single_ne hi]
  rfl

/-! ## Arithmetic helpers -/

theorem ind_sub_ind (p : Bool) : ind (K := QStar) p * (ind p + -𝟙) = 𝟘 := by
  cases p
  · exact zero_mul _
  · rw [ind_true, add_neg_cancel, mul_zero]

theorem card_succ_ne_zero (A : Child b → Bool) : card (K := QStar) b A + 𝟙 ≠ 𝟘 := by
  have h := natCast_succ_ne_zero (K := QStar) (cnt b A)
  have e : natCast (K := QStar) (TreeN.succ (cnt b A)) = card b A + 𝟙 := by
    show 𝟙 + natCast (K := QStar) (cnt b A) = _
    exact add_comm _ _
  rw [e] at h
  exact h

theorem eq_zero_of_mul_eq_zero' {a x : QStar} (ha : a ≠ 𝟘) (h : a * x = 𝟘) : x = 𝟘 :=
  eq_zero_of_mul_eq_zero_left ha h

theorem sub_ne_zero_of_ne {a c : QStar} (h : a ≠ c) : a + -c ≠ 𝟘 :=
  fun e => h ((sub_eq_zero_iff a c).mp e)

/-! ## `R_A`: the three eigen-directions -/

/-- **Constant-potential kernel** of `R_A`: `R_A κ_A = 0`. -/
theorem respR_eig_kap (A : Child b → Bool) : IsEigen (respR A) 𝟘 (kapR A) := by
  intro u
  rw [zero_mul]
  cases u with
  | center =>
    rw [act_respR_center]
    show -(sumC b (fun j => ind (A j) * (ind (A j) + -𝟙))) = 𝟘
    rw [sumC_eq_zero (fun j => ind_sub_ind (A j)), neg_zero]
  | leaf i =>
    rw [act_respR_leaf]
    exact ind_sub_ind (A i)

/-- **Sum-zero child differences** are eigenvectors of eigenvalue `1`. -/
theorem respR_eig_T (A : Child b → Bool) {x : LV b → QStar} (hx : InT A x) :
    IsEigen (respR A) 𝟙 x := by
  intro u
  rw [one_mul]
  cases u with
  | center =>
    rw [act_respR_center, hx.center,
      sumC_congr (fun j => by rw [sub_zero', ← inT_leaf_eq A hx j]), hx.total, neg_zero]
  | leaf i => rw [act_respR_leaf, hx.center, sub_zero', ← inT_leaf_eq A hx i]

/-- **The relative direction** `z_A` has eigenvalue `k + 1`. -/
theorem respR_eig_z (A : Child b → Bool) : IsEigen (respR A) (card b A + 𝟙) (zR A) := by
  have hl : ∀ j, ind (K := QStar) (A j) * (zR A (LV.leaf j) + -zR A LV.center) =
      (card b A + 𝟙) * ind (A j) := fun j => by
    show ind (A j) * (ind (A j) + -(-card b A)) = _
    rw [neg_neg, left_distrib, ind_mul_self, right_distrib, one_mul, add_comm, mul_comm]
  intro u
  cases u with
  | center =>
    rw [act_respR_center, sumC_congr hl, sumC_mul_left, ← card_eq_sum (K := QStar) b A]
    show _ = (card b A + 𝟙) * -card b A
    rw [mul_neg, mul_comm]
  | leaf i => rw [act_respR_leaf, hl]; rfl

/-- **Extra zero directions on the full carrier**: absent leaves `e_j`, `j ∉ A`. -/
theorem respR_eig_absent (A : Child b → Bool) {j : Child b} (hj : A j = false) :
    IsEigen (respR A) 𝟘 (dV (LV.leaf j)) := by
  intro u
  rw [zero_mul, act_dV]
  cases u with
  | center =>
    show -ind (A j) = 𝟘
    rw [hj, ind_false, neg_zero]
  | leaf i =>
    show ind (A i) * delta j 𝟙 i = 𝟘
    cases Child.decEq i j with
    | isTrue e => rw [e, hj, ind_false, zero_mul]
    | isFalse n => rw [delta_ne _ n, mul_zero]

/-! ## Linearity helpers -/

theorem act_congr_fun (X : Op b) {f g : LV b → QStar} (h : ∀ x, f x = g x) (u : LV b) :
    act X f u = act X g u :=
  sumV_congr fun w => by rw [h w]

theorem act_smul' (X : Op b) (t : QStar) (g : LV b → QStar) (u : LV b) :
    act X (fun y => t * g y) u = t * act X g u := by
  show sumV b (fun w => X u w * (t * g w)) = t * sumV b (fun w => X u w * g w)
  rw [← sumV_mul_left]
  exact sumV_congr fun w => mul_left_comm _ _ _

theorem isEigen_zero_iff (X : Op b) (f : LV b → QStar) :
    IsEigen X 𝟘 f ↔ ∀ u, act X f u = 𝟘 :=
  ⟨fun h u => (h u).trans (zero_mul _), fun h u => (h u).trans (zero_mul _).symm⟩

/-- Off-retained part of a potential: its values at the absent leaves. -/
def offR (A : Child b → Bool) (f : LV b → QStar) : LV b → QStar
  | LV.center => 𝟘
  | LV.leaf i => ind (!(A i)) * f (LV.leaf i)

theorem neg_mul_cancel_zero {x y : QStar} (h : x + -y = x) : y = 𝟘 := by
  have h2 : x + -y = x + 𝟘 := by rw [add_zero]; exact h
  exact neg_eq_zero' (add_left_cancel h2)

/-! ## `R_A`: exact eigenspaces -/

/-- **Exact eigenvalue-`1` eigenspace of `R_A`**: it is the transverse carrier `T_A`. -/
theorem respR_eig_one_iff (A : Child b → Bool) (f : LV b → QStar) :
    IsEigen (respR A) 𝟙 f ↔ InT A f := by
  constructor
  · intro h
    have hl : ∀ i, ind (K := QStar) (A i) * (f (LV.leaf i) + -f LV.center) = f (LV.leaf i) :=
      fun i => by rw [← act_respR_leaf, h, one_mul]
    have hab : ∀ i, A i = false → f (LV.leaf i) = 𝟘 := fun i hi => by
      rw [← hl i, hi, ind_false, zero_mul]
    have hc0 := h LV.center
    rw [act_respR_center, sumC_congr hl, one_mul] at hc0
    have hr : f LV.center = 𝟘 := by
      cases ha : anyC b A with
      | true =>
        obtain ⟨i0, hi0⟩ := (anyC_true_iff b A).mp ha
        have e := hl i0
        rw [hi0, ind_true, one_mul] at e
        exact neg_mul_cancel_zero e
      | false =>
        have hA := (anyC_false_iff b A).mp ha
        rw [← hc0, sumC_eq_zero (fun i => hab i (hA i)), neg_zero]
    refine ⟨hr, hab, ?_⟩
    rw [hr] at hc0
    exact neg_eq_zero' hc0
  · exact respR_eig_T A

/-- **Kernel of `R_A` on the retained carrier** is exactly `span{κ_A}` (dimension `1`). -/
theorem respR_ret_kernel_iff (A : Child b → Bool) {f : LV b → QStar} (hf : RetSupp A f) :
    IsEigen (respR A) 𝟘 f ↔ ∀ u, f u = f LV.center * kapR A u := by
  rw [isEigen_zero_iff, respR_kernel]
  constructor
  · intro h u
    cases u with
    | center => exact (mul_one _).symm
    | leaf i =>
      show _ = f LV.center * ind (A i)
      cases hi : A i with
      | true => rw [h i hi, ind_true, mul_one]
      | false => rw [hf i hi, ind_false, mul_zero]
  · intro h i hi
    rw [h (LV.leaf i)]
    show f LV.center * ind (A i) = f LV.center
    rw [hi, ind_true, mul_one]

/-- **Kernel of `R_A` on the full zero-extended carrier**: `span{κ_A}` plus the absent leaves. -/
theorem respR_kernel_full (A : Child b → Bool) (f : LV b → QStar) :
    IsEigen (respR A) 𝟘 f ↔ ∀ u, f u = f LV.center * kapR A u + offR A f u := by
  rw [isEigen_zero_iff, respR_kernel]
  constructor
  · intro h u
    cases u with
    | center =>
      show _ = f LV.center * 𝟙 + 𝟘
      rw [mul_one, add_zero]
    | leaf i =>
      show _ = f LV.center * ind (A i) + ind (!(A i)) * f (LV.leaf i)
      cases hi : A i with
      | true =>
        show _ = f LV.center * 𝟙 + 𝟘 * f (LV.leaf i)
        rw [h i hi, mul_one, zero_mul, add_zero]
      | false =>
        show _ = f LV.center * 𝟘 + 𝟙 * f (LV.leaf i)
        rw [mul_zero, zero_add, one_mul]
  · intro h i hi
    rw [h (LV.leaf i)]
    show f LV.center * ind (A i) + ind (!(A i)) * f (LV.leaf i) = f LV.center
    rw [hi, ind_true, mul_one]
    show f LV.center + 𝟘 * f (LV.leaf i) = f LV.center
    rw [zero_mul, add_zero]

/-- **Exact eigenvalue-`(k+1)` eigenspace of `R_A`** (`k ≥ 1`): it is `span{z_A}` (dimension `1`). -/
theorem respR_eig_top_iff (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) (f : LV b → QStar) :
    IsEigen (respR A) (card b A + 𝟙) f ↔ ∃ t, ∀ u, f u = t * zR A u := by
  constructor
  · intro h
    have hk := card_ne_zero (K := QStar) h0
    have hl : ∀ i, ind (K := QStar) (A i) * (f (LV.leaf i) + -f LV.center) =
        (card b A + 𝟙) * f (LV.leaf i) := fun i => by rw [← act_respR_leaf, h]
    have hin : ∀ i, A i = true → card b A * f (LV.leaf i) = -f LV.center := fun i hi => by
      have e := hl i
      rw [hi, ind_true, one_mul, right_distrib, one_mul, add_comm (card b A * _)] at e
      exact (add_left_cancel e).symm
    refine ⟨inv (card b A) * -f LV.center, fun u => ?_⟩
    cases u with
    | center =>
      show _ = inv (card b A) * -f LV.center * -card b A
      rw [mul_neg, mul_right_comm, inv_mul_self hk, one_mul, neg_neg]
    | leaf i =>
      show _ = inv (card b A) * -f LV.center * ind (A i)
      cases hi : A i with
      | true => rw [ind_true, mul_one]; exact eq_inv_mul_of_mul_eq hk (hin i hi)
      | false =>
        rw [ind_false, mul_zero]
        have e := hl i
        rw [hi, ind_false, zero_mul] at e
        exact eq_zero_of_mul_eq_zero_left (card_succ_ne_zero A) e.symm
  · intro ⟨t, ht⟩ u
    rw [act_congr_fun _ ht, act_smul', respR_eig_z A u, ht u, mul_left_comm]

/-- **No other eigenvalue**: if `λ ∉ {0, 1, k + 1}`, the only solution of `R_A f = λ f` is `0`
(every selection `A`, including `A = ∅`). -/
theorem respR_eig_other (A : Child b → Bool) {lam : QStar} (h0 : lam ≠ 𝟘) (h1 : lam ≠ 𝟙)
    (hk : lam ≠ card b A + 𝟙) {f : LV b → QStar} (h : IsEigen (respR A) lam f) : ∀ u, f u = 𝟘 := by
  have hl : ∀ i, ind (K := QStar) (A i) * (f (LV.leaf i) + -f LV.center) = lam * f (LV.leaf i) :=
    fun i => by rw [← act_respR_leaf, h]
  have hab : ∀ i, A i = false → f (LV.leaf i) = 𝟘 := fun i hi => by
    have e := hl i
    rw [hi, ind_false, zero_mul] at e
    exact eq_zero_of_mul_eq_zero_left h0 e.symm
  have hsupp : ∀ i, ind (K := QStar) (A i) * f (LV.leaf i) = f (LV.leaf i) := ind_mul_supp hab
  -- the summed leaf equations
  have hsum : sumC b (fun i => f (LV.leaf i)) + -(card b A * f LV.center) =
      lam * sumC b (fun i => f (LV.leaf i)) := by
    have e := sumC_congr hl
    rw [sumC_mul_left, sumC_congr (fun i => mul_sub (ind (A i)) (f (LV.leaf i)) (f LV.center)),
      sumC_sub, sumC_congr hsupp, sumC_mul_right, ← card_eq_sum (K := QStar) b A] at e
    exact e
  -- the center equation
  have hc : f LV.center + sumC b (fun i => f (LV.leaf i)) = 𝟘 := by
    have e := h LV.center
    rw [act_respR_center, sumC_congr hl, sumC_mul_left] at e
    have e2 : lam * (f LV.center + sumC b (fun i => f (LV.leaf i))) = 𝟘 := by
      rw [left_distrib, ← e, add_comm, add_neg_cancel]
    exact eq_zero_of_mul_eq_zero_left h0 e2
  have hS : sumC b (fun i => f (LV.leaf i)) = -f LV.center := by
    rw [add_comm] at hc
    exact add_eq_zero_iff_eq_neg hc
  rw [hS, mul_neg, ← neg_add] at hsum
  have e3 : (card b A + 𝟙) * f LV.center = lam * f LV.center := by
    rw [right_distrib, one_mul, add_comm, ← neg_neg (f LV.center + card b A * f LV.center), hsum,
      neg_neg]
  have hr : f LV.center = 𝟘 := by
    have e4 : (card b A + 𝟙 + -lam) * f LV.center = 𝟘 := by
      rw [sub_mul, e3, add_neg_cancel]
    exact eq_zero_of_mul_eq_zero_left (sub_ne_zero_of_ne (fun e => hk e.symm)) e4
  intro u
  cases u with
  | center => exact hr
  | leaf i =>
    cases hi : A i with
    | false => exact hab i hi
    | true =>
      have e := hl i
      rw [hi, ind_true, one_mul, hr, sub_zero'] at e
      have e5 : (𝟙 + -lam) * f (LV.leaf i) = 𝟘 := by
        rw [sub_mul, one_mul, ← e, add_neg_cancel]
      exact eq_zero_of_mul_eq_zero_left (sub_ne_zero_of_ne (fun e => h1 e.symm)) e5

/-- `k = 0`: `R_∅ = 0`, every potential is in the kernel and no nonzero eigenvalue occurs. -/
theorem respR_empty_spec (A : Child b → Bool) (hA : ∀ i, A i = false) :
    (∀ f, IsEigen (respR A) 𝟘 f) ∧
      ∀ lam f, lam ≠ 𝟘 → IsEigen (respR A) lam f → ∀ u, f u = 𝟘 := by
  have hz := respR_empty A hA
  have hact : ∀ f u, act (respR A) f u = 𝟘 := fun f u =>
    sumV_eq_zero fun w => by rw [hz u w, zero_mul]
  refine ⟨fun f u => by rw [hact, zero_mul], fun lam f hl h u => ?_⟩
  have e := h u
  rw [hact] at e
  exact eq_zero_of_mul_eq_zero_left hl e.symm

/-! ## `R_A`: explicit decomposition of the carrier into eigenspaces -/

/-- Coefficient of `z_A` in the decomposition. -/
def spBeta (A : Child b → Bool) (f : LV b → QStar) : QStar :=
  inv (card b A + 𝟙) * (meanA A f + -f LV.center)

/-- Coefficient of `κ_A` in the decomposition. -/
def spAlpha (A : Child b → Bool) (f : LV b → QStar) : QStar := meanA A f + -spBeta A f

/-- **Spanning**: every potential on the full carrier is
`f = α κ_A + x + β z_A + y`, with `x = P_A f ∈ T_A` (eigenvalue `1`), `κ_A` (eigenvalue `0`),
`z_A` (eigenvalue `k + 1`) and `y = offR A f` supported on the absent leaves (eigenvalue `0`). -/
theorem respR_decomp (A : Child b → Bool) (f : LV b → QStar) (u : LV b) :
    f u = spAlpha A f * kapR A u + act (respP A) f u + spBeta A f * zR A u + offR A f u := by
  cases u with
  | center =>
    rw [act_respP_center]
    show _ = spAlpha A f * 𝟙 + 𝟘 + spBeta A f * -card b A + 𝟘
    have hb : (card b A + 𝟙) * spBeta A f = meanA A f + -f LV.center := by
      unfold spBeta
      rw [← mul_assoc, mul_inv_self (card_succ_ne_zero A), one_mul]
    have hbb : spBeta A f + spBeta A f * card b A = (card b A + 𝟙) * spBeta A f := by
      rw [right_distrib, one_mul, mul_comm, add_comm]
    unfold spAlpha
    rw [mul_one, add_zero, add_zero, mul_neg, add_assoc, ← neg_add, hbb, hb, neg_add, neg_neg,
      ← add_assoc, add_neg_cancel, zero_add]
  | leaf i =>
    rw [act_respP_leaf]
    show _ = spAlpha A f * ind (A i) + ind (A i) * (f (LV.leaf i) + -meanA A f) +
      spBeta A f * ind (A i) + ind (!(A i)) * f (LV.leaf i)
    cases A i with
    | true =>
      show _ = spAlpha A f * 𝟙 + 𝟙 * (f (LV.leaf i) + -meanA A f) + spBeta A f * 𝟙 + 𝟘 * f (LV.leaf i)
      unfold spAlpha
      rw [mul_one, mul_one, one_mul, zero_mul, add_zero, add_right_comm (meanA A f),
        sub_add_cancel', add_comm, sub_add_cancel']
    | false =>
      show _ = spAlpha A f * 𝟘 + 𝟘 * (f (LV.leaf i) + -meanA A f) + spBeta A f * 𝟘 + 𝟙 * f (LV.leaf i)
      rw [mul_zero, zero_mul, mul_zero, add_zero, add_zero, zero_add, one_mul]

/-- The components of `respR_decomp` lie in the claimed eigenspaces. -/
theorem respR_decomp_parts (A : Child b → Bool) (f : LV b → QStar) :
    IsEigen (respR A) 𝟘 (kapR A) ∧ IsEigen (respR A) 𝟙 (act (respP A) f) ∧
      IsEigen (respR A) (card b A + 𝟙) (zR A) ∧ IsEigen (respR A) 𝟘 (offR A f) := by
  refine ⟨respR_eig_kap A, ?_, respR_eig_z A, ?_⟩
  · apply respR_eig_T
    obtain ⟨hc, hs, hz⟩ := (respP_range A (act (respP A) f)).mp ⟨f, fun _ => rfl⟩
    refine ⟨hc, hs, ?_⟩
    rw [sumV_eq, hc, zero_add] at hz
    exact hz
  · rw [isEigen_zero_iff, respR_kernel]
    intro i hi
    show ind (!(A i)) * f (LV.leaf i) = 𝟘
    rw [hi]
    exact zero_mul _

/-- **Directness**: for `k ≥ 1` the decomposition is unique — if
`α κ_A + x + β z_A + y = 0` with `x ∈ T_A` and `y` supported on the absent leaves, then all four
components vanish. -/
theorem respR_decomp_unique (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) {α β : QStar}
    {x y : LV b → QStar} (hx : InT A x) (hyc : y LV.center = 𝟘)
    (hyA : ∀ i, A i = true → y (LV.leaf i) = 𝟘)
    (h : ∀ u, α * kapR A u + x u + β * zR A u + y u = 𝟘) :
    α = 𝟘 ∧ β = 𝟘 ∧ (∀ u, x u = 𝟘) ∧ (∀ u, y u = 𝟘) := by
  have hk := card_ne_zero (K := QStar) h0
  have hc := h LV.center
  have hc' : α + -(β * card b A) = 𝟘 := by
    have e : α * kapR A LV.center + x LV.center + β * zR A LV.center + y LV.center =
        α + -(β * card b A) := by
      show α * 𝟙 + x LV.center + β * -card b A + y LV.center = _
      rw [hx.center, hyc, mul_one, add_zero, add_zero, mul_neg]
    rw [← e]
    exact hc
  have hαe : α = β * card b A := eq_of_add_neg_eq_zero hc'
  have hxA : ∀ j, x (LV.leaf j) = ind (A j) * -(α + β) := fun j => by
    cases hj : A j with
    | false => rw [hx.absent j hj, ind_false, zero_mul]
    | true =>
      rw [ind_true, one_mul]
      have e := h (LV.leaf j)
      have e2 : α * kapR A (LV.leaf j) + x (LV.leaf j) + β * zR A (LV.leaf j) + y (LV.leaf j) =
          x (LV.leaf j) + (α + β) := by
        show α * ind (A j) + x (LV.leaf j) + β * ind (A j) + y (LV.leaf j) = _
        rw [hj, hyA j hj, ind_true, mul_one, mul_one, add_zero, add_comm α, add_assoc]
      rw [e2] at e
      exact add_eq_zero_iff_eq_neg e
  have hsum : card b A * -(α + β) = 𝟘 := by
    rw [card_eq_sum, ← sumC_mul_right, ← sumC_congr hxA]
    exact hx.total
  have hab : α + β = 𝟘 := neg_eq_zero' (eq_zero_of_mul_eq_zero_left hk hsum)
  have hβ : β = 𝟘 := by
    rw [hαe] at hab
    have e : (card b A + 𝟙) * β = 𝟘 := by
      rw [right_distrib, one_mul, mul_comm]
      exact hab
    exact eq_zero_of_mul_eq_zero_left (card_succ_ne_zero A) e
  have hα : α = 𝟘 := by rw [hαe, hβ, zero_mul]
  have hx0 : ∀ u, x u = 𝟘 := fun u => by
    cases u with
    | center => exact hx.center
    | leaf j => rw [hxA j, hα, hβ, add_zero, neg_zero, mul_zero]
  refine ⟨hα, hβ, hx0, fun u => ?_⟩
  have e := h u
  rw [hα, hβ, zero_mul, zero_mul, hx0 u, zero_add, add_zero, zero_add] at e
  exact e

/-! ## Dimension of the eigenvalue-`1` eigenspace `T_A`: an explicit basis of `k − 1` vectors -/

theorem pv_inT {A : Child b → Bool} {i0 i : Child b} (h0 : A i0 = true) (hi : A i = true) :
    InT A (pv i0 i) := by
  obtain ⟨hc, hs, hz⟩ := (respP_range A (pv i0 i)).mp (pv_mem_range h0 hi)
  refine ⟨hc, hs, ?_⟩
  rw [sumV_eq, hc, zero_add] at hz
  exact hz

theorem ind_remove_pv (A : Child b → Bool) (i0 i : Child b) (c : QStar) (u : LV b) :
    ind (K := QStar) (A i) * c * pv i0 i u = ind (removeSel A i0 i) * c * pv i0 i u := by
  cases Child.decEq i i0 with
  | isTrue e => rw [e, pv_self, mul_zero, mul_zero]
  | isFalse n =>
    show _ = ind (A i && !(single i0 i)) * c * pv i0 i u
    rw [single_ne n]
    cases A i <;> rfl

/-- **`dim T_A = k − 1`**: the vectors `p_i = e_i − e_{i₀}`, `i ∈ A ∖ {i₀}`, lie in `T_A`, span it,
are linearly independent, and there are `cnt(A ∖ {i₀})` of them with `cnt(A ∖ {i₀}) + 1 = k`. -/
theorem transverse_basis (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) :
    (∀ i, removeSel A i0 i = true → InT A (pv i0 i)) ∧
    (∀ x, InT A x → ∀ u, x u = sumC b (fun i => ind (removeSel A i0 i) * x (LV.leaf i) * pv i0 i u)) ∧
    (∀ a : Child b → QStar, (∀ u, sumC b (fun i => ind (removeSel A i0 i) * a i * pv i0 i u) = 𝟘) →
      ∀ i, removeSel A i0 i = true → a i = 𝟘) ∧
    cnt b (removeSel A i0) + TreeN.one = cnt b A := by
  refine ⟨fun i hi => pv_inT h0 (removeSel_true hi).1, fun x hx u => ?_, fun a ha i hi =>
    pv_indep (A := removeSel A i0) i0 ha i hi (removeSel_true hi).2, cnt_remove A h0⟩
  rw [respP_range_expand i0 ⟨x, act_respP_inT A hx⟩ u]
  exact sumC_congr fun i => ind_remove_pv A i0 i _ u

/-- **Multiplicity summary for `R_A`, `k ≥ 1`, on the retained carrier `{r} ∪ A`.**  The three
eigenspaces are `span{κ_A}`, `T_A` and `span{z_A}`; `κ_A`, `z_A` are nonzero, `T_A` has a basis of
`cnt(A ∖ {i₀})` vectors with `cnt(A ∖ {i₀}) + 1 = k`, so the multiplicities are `1, k − 1, 1`
(total `k + 1`); no other eigenvalue occurs. -/
theorem respR_spectrum (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) :
    (∀ f, RetSupp A f → (IsEigen (respR A) 𝟘 f ↔ ∀ u, f u = f LV.center * kapR A u)) ∧
    (∀ f, IsEigen (respR A) 𝟙 f ↔ InT A f) ∧
    (∀ f, IsEigen (respR A) (card b A + 𝟙) f ↔ ∃ t, ∀ u, f u = t * zR A u) ∧
    kapR A LV.center ≠ 𝟘 ∧ zR A (LV.leaf i0) ≠ 𝟘 ∧
    cnt b (removeSel A i0) + TreeN.one = cnt b A ∧
    (∀ lam f, lam ≠ 𝟘 → lam ≠ 𝟙 → lam ≠ card b A + 𝟙 → IsEigen (respR A) lam f → ∀ u, f u = 𝟘) :=
  ⟨fun _ hf => respR_ret_kernel_iff A hf, respR_eig_one_iff A, respR_eig_top_iff A h0,
    one_ne_zero', by show ind (A i0) ≠ 𝟘; rw [h0]; exact one_ne_zero', cnt_remove A h0,
    fun _ _ h0' h1 hk h => respR_eig_other A h0' h1 hk h⟩

/-- The three eigenvalues of `R_A` (`k ≥ 1`) are pairwise distinct: `0 ≠ 1 ≠ k + 1 ≠ 0`. -/
theorem respR_eigenvalues_distinct (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) :
    (𝟘 : QStar) ≠ 𝟙 ∧ (𝟙 : QStar) ≠ card b A + 𝟙 ∧ (𝟘 : QStar) ≠ card b A + 𝟙 := by
  refine ⟨fun e => one_ne_zero' e.symm, fun e => card_ne_zero (K := QStar) h0 ?_,
    fun e => card_succ_ne_zero A e.symm⟩
  have e2 : (𝟘 : QStar) + 𝟙 = card b A + 𝟙 := by rw [zero_add]; exact e
  exact (add_right_cancel e2).symm

/-! ## Grounded `R_A` -/

/-- **Grounded `R_A`** (center grounded): the child block is `diag(1_A)`. -/
theorem respR_grounded_block (A : Child b → Bool) (x : Child b → QStar) (i : Child b) :
    sumC b (fun j => respR A (LV.leaf i) (LV.leaf j) * x j) = ind (A i) * x i := by
  show sumC b (fun j => ind (A i) * delta j 𝟙 i * x j) = _
  rw [sumC_congr (fun j => mul_assoc _ _ _), sumC_mul_left, sumC_delta_mul']

/-- On the retained children the grounded `R_A` is the identity: its only eigenvalue is `1`
(multiplicity `k`), and it has no kernel there. -/
theorem respR_grounded_eig_iff (A : Child b → Bool) {lam : QStar} {x : Child b → QStar}
    (hx : ∀ i, A i = false → x i = 𝟘)
    (h : ∀ i, sumC b (fun j => respR A (LV.leaf i) (LV.leaf j) * x j) = lam * x i) :
    lam = 𝟙 ∨ ∀ i, x i = 𝟘 := by
  match decEqK lam 𝟙 with
  | isTrue e => exact Or.inl e
  | isFalse n =>
    refine Or.inr fun i => ?_
    have e := h i
    rw [respR_grounded_block] at e
    cases hi : A i with
    | false => exact hx i hi
    | true =>
      rw [hi, ind_true, one_mul] at e
      have e2 : (𝟙 + -lam) * x i = 𝟘 := by rw [sub_mul, one_mul, ← e, add_neg_cancel]
      exact eq_zero_of_mul_eq_zero_left (sub_ne_zero_of_ne (fun e' => n e'.symm)) e2

theorem respR_grounded_identity (A : Child b → Bool) {x : Child b → QStar}
    (hx : ∀ i, A i = false → x i = 𝟘) (i : Child b) :
    sumC b (fun j => respR A (LV.leaf i) (LV.leaf j) * x j) = 𝟙 * x i := by
  rw [respR_grounded_block, one_mul]
  cases hi : A i with
  | false => rw [hx i hi, ind_false, zero_mul]
  | true => rw [ind_true, one_mul]

/-! ## `P_A`: exact eigenspaces and decomposition -/

/-- The constant potential `1_A` of the retained child carrier. -/
def kapP (A : Child b → Bool) : LV b → QStar
  | LV.center => 𝟘
  | LV.leaf i => ind (A i)

/-- Off-retained part for `P_A`: center value and absent leaves. -/
def offP (A : Child b → Bool) (f : LV b → QStar) : LV b → QStar
  | LV.center => f LV.center
  | LV.leaf i => ind (!(A i)) * f (LV.leaf i)

/-- Potentials supported on the retained child carrier `A`. -/
def ChildSupp (A : Child b → Bool) (f : LV b → QStar) : Prop :=
  f LV.center = 𝟘 ∧ ∀ i, A i = false → f (LV.leaf i) = 𝟘

theorem respP_eig_kap (A : Child b → Bool) : IsEigen (respP A) 𝟘 (kapP A) := by
  rw [isEigen_zero_iff, respP_kernel]
  intro i j hi hj
  show ind (A i) = ind (A j)
  rw [hi, hj]

/-- **Exact eigenvalue-`1` eigenspace of `P_A`**: the transverse carrier `T_A`. -/
theorem respP_eig_one_iff (A : Child b → Bool) (f : LV b → QStar) :
    IsEigen (respP A) 𝟙 f ↔ InT A f := by
  constructor
  · intro h
    have hc : f LV.center = 𝟘 := by
      rw [← one_mul (f LV.center), ← h LV.center, act_respP_center]
    have hl : ∀ i, ind (K := QStar) (A i) * (f (LV.leaf i) + -meanA A f) = f (LV.leaf i) :=
      fun i => by rw [← act_respP_leaf, h, one_mul]
    have hab : ∀ i, A i = false → f (LV.leaf i) = 𝟘 := fun i hi => by
      rw [← hl i, hi, ind_false, zero_mul]
    refine ⟨hc, hab, ?_⟩
    cases ha : anyC b A with
    | false =>
      have hA := (anyC_false_iff b A).mp ha
      exact sumC_eq_zero fun i => hab i (hA i)
    | true =>
      obtain ⟨i0, hi0⟩ := (anyC_true_iff b A).mp ha
      have e := hl i0
      rw [hi0, ind_true, one_mul] at e
      have hm : meanA A f = 𝟘 := neg_mul_cancel_zero e
      unfold meanA at hm
      have hs := eq_zero_of_mul_eq_zero_left (inv_ne_zero (card_ne_zero (K := QStar) hi0)) hm
      rw [sumC_congr (ind_mul_supp hab)] at hs
      exact hs
  · intro hx u
    rw [act_respP_inT A hx, one_mul]

/-- **Kernel of `P_A` on the retained child carrier** (`k ≥ 1`): exactly `span{1_A}` (dimension 1). -/
theorem respP_ret_kernel_iff (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true)
    {f : LV b → QStar} (hf : ChildSupp A f) :
    IsEigen (respP A) 𝟘 f ↔ ∀ u, f u = f (LV.leaf i0) * kapP A u := by
  rw [isEigen_zero_iff, respP_kernel]
  constructor
  · intro h u
    cases u with
    | center => rw [hf.1]; exact (mul_zero _).symm
    | leaf i =>
      show _ = f (LV.leaf i0) * ind (A i)
      cases hi : A i with
      | true => rw [h i i0 hi h0, ind_true, mul_one]
      | false => rw [hf.2 i hi, ind_false, mul_zero]
  · intro h i j hi hj
    rw [h (LV.leaf i), h (LV.leaf j)]
    show f (LV.leaf i0) * ind (A i) = f (LV.leaf i0) * ind (A j)
    rw [hi, hj]

/-- **Kernel of `P_A` on the full carrier** (`k ≥ 1`): `span{1_A}` plus the center and the absent
leaves (`1 + (b − k)` extra zero directions). -/
theorem respP_kernel_full (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) (f : LV b → QStar) :
    IsEigen (respP A) 𝟘 f ↔ ∀ u, f u = f (LV.leaf i0) * kapP A u + offP A f u := by
  rw [isEigen_zero_iff, respP_kernel]
  constructor
  · intro h u
    cases u with
    | center =>
      show _ = f (LV.leaf i0) * 𝟘 + f LV.center
      rw [mul_zero, zero_add]
    | leaf i =>
      show _ = f (LV.leaf i0) * ind (A i) + ind (!(A i)) * f (LV.leaf i)
      cases hi : A i with
      | true =>
        show _ = f (LV.leaf i0) * 𝟙 + 𝟘 * f (LV.leaf i)
        rw [h i i0 hi h0, mul_one, zero_mul, add_zero]
      | false =>
        show _ = f (LV.leaf i0) * 𝟘 + 𝟙 * f (LV.leaf i)
        rw [mul_zero, zero_add, one_mul]
  · intro h i j hi hj
    have e : ∀ l, A l = true → f (LV.leaf l) = f (LV.leaf i0) := fun l hl => by
      rw [h (LV.leaf l)]
      show f (LV.leaf i0) * ind (A l) + ind (!(A l)) * f (LV.leaf l) = _
      rw [hl]
      show f (LV.leaf i0) * 𝟙 + 𝟘 * f (LV.leaf l) = _
      rw [mul_one, zero_mul, add_zero]
    rw [e i hi, e j hj]

/-- **No other eigenvalue of `P_A`**: `λ ∉ {0, 1}` forces `f = 0` (every selection `A`). -/
theorem respP_eig_other (A : Child b → Bool) {lam : QStar} (h0 : lam ≠ 𝟘) (h1 : lam ≠ 𝟙)
    {f : LV b → QStar} (h : IsEigen (respP A) lam f) : ∀ u, f u = 𝟘 := by
  have hc : f LV.center = 𝟘 := by
    have e := h LV.center
    rw [act_respP_center] at e
    exact eq_zero_of_mul_eq_zero_left h0 e.symm
  have hl : ∀ i, ind (K := QStar) (A i) * (f (LV.leaf i) + -meanA A f) = lam * f (LV.leaf i) :=
    fun i => by rw [← act_respP_leaf, h]
  have hab : ∀ i, A i = false → f (LV.leaf i) = 𝟘 := fun i hi => by
    have e := hl i
    rw [hi, ind_false, zero_mul] at e
    exact eq_zero_of_mul_eq_zero_left h0 e.symm
  have hm : meanA A f = 𝟘 := by
    cases ha : anyC b A with
    | false =>
      have hA := (anyC_false_iff b A).mp ha
      unfold meanA
      rw [sumC_eq_zero (fun i => by rw [hA i, ind_false, zero_mul]), mul_zero]
    | true =>
      have hd := sum_dev_zero A ((anyC_true_iff b A).mp ha) f
      rw [sumC_congr hl, sumC_mul_left] at hd
      have hS := eq_zero_of_mul_eq_zero_left h0 hd
      unfold meanA
      rw [sumC_congr (ind_mul_supp hab), hS, mul_zero]
  intro u
  cases u with
  | center => exact hc
  | leaf i =>
    cases hi : A i with
    | false => exact hab i hi
    | true =>
      have e := hl i
      rw [hi, ind_true, one_mul, hm, sub_zero'] at e
      have e2 : (𝟙 + -lam) * f (LV.leaf i) = 𝟘 := by rw [sub_mul, one_mul, ← e, add_neg_cancel]
      exact eq_zero_of_mul_eq_zero_left (sub_ne_zero_of_ne (fun e' => h1 e'.symm)) e2

/-- **Spanning for `P_A`**: `f = μ_A(f) 1_A + P_A f + offP A f` (every selection). -/
theorem respP_decomp (A : Child b → Bool) (f : LV b → QStar) (u : LV b) :
    f u = meanA A f * kapP A u + act (respP A) f u + offP A f u := by
  cases u with
  | center =>
    rw [act_respP_center]
    show _ = meanA A f * 𝟘 + 𝟘 + f LV.center
    rw [mul_zero, add_zero, zero_add]
  | leaf i =>
    rw [act_respP_leaf]
    show _ = meanA A f * ind (A i) + ind (A i) * (f (LV.leaf i) + -meanA A f) +
      ind (!(A i)) * f (LV.leaf i)
    cases A i with
    | true =>
      show _ = meanA A f * 𝟙 + 𝟙 * (f (LV.leaf i) + -meanA A f) + 𝟘 * f (LV.leaf i)
      rw [mul_one, one_mul, zero_mul, add_zero, add_comm, sub_add_cancel']
    | false =>
      show _ = meanA A f * 𝟘 + 𝟘 * (f (LV.leaf i) + -meanA A f) + 𝟙 * f (LV.leaf i)
      rw [mul_zero, zero_mul, add_zero, zero_add, one_mul]

/-- **Directness for `P_A`** (`k ≥ 1`). -/
theorem respP_decomp_unique (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) {α : QStar}
    {x y : LV b → QStar} (hx : InT A x) (hyA : ∀ i, A i = true → y (LV.leaf i) = 𝟘)
    (h : ∀ u, α * kapP A u + x u + y u = 𝟘) :
    α = 𝟘 ∧ (∀ u, x u = 𝟘) ∧ (∀ u, y u = 𝟘) := by
  have hk := card_ne_zero (K := QStar) h0
  have hxA : ∀ j, x (LV.leaf j) = ind (A j) * -α := fun j => by
    cases hj : A j with
    | false => rw [hx.absent j hj, ind_false, zero_mul]
    | true =>
      rw [ind_true, one_mul]
      have e := h (LV.leaf j)
      have e2 : α * kapP A (LV.leaf j) + x (LV.leaf j) + y (LV.leaf j) = x (LV.leaf j) + α := by
        show α * ind (A j) + x (LV.leaf j) + y (LV.leaf j) = _
        rw [hj, hyA j hj, ind_true, mul_one, add_zero, add_comm]
      rw [e2] at e
      exact add_eq_zero_iff_eq_neg e
  have hsum : card b A * -α = 𝟘 := by
    rw [card_eq_sum, ← sumC_mul_right, ← sumC_congr hxA]
    exact hx.total
  have hα : α = 𝟘 := neg_eq_zero' (eq_zero_of_mul_eq_zero_left hk hsum)
  have hx0 : ∀ u, x u = 𝟘 := fun u => by
    cases u with
    | center => exact hx.center
    | leaf j => rw [hxA j, hα, neg_zero, mul_zero]
  refine ⟨hα, hx0, fun u => ?_⟩
  have e := h u
  rw [hα, zero_mul, hx0 u, zero_add, zero_add] at e
  exact e

/-- **Multiplicity summary for `P_A`, `k ≥ 1`, on the retained child carrier `A`**: eigenvalue `0`
on `span{1_A}` (multiplicity 1), eigenvalue `1` on `T_A` (multiplicity `k − 1`, basis
`transverse_basis`), no other eigenvalue. -/
theorem respP_spectrum (A : Child b → Bool) {i0 : Child b} (h0 : A i0 = true) :
    (∀ f, ChildSupp A f → (IsEigen (respP A) 𝟘 f ↔ ∀ u, f u = f (LV.leaf i0) * kapP A u)) ∧
    (∀ f, IsEigen (respP A) 𝟙 f ↔ InT A f) ∧
    kapP A (LV.leaf i0) ≠ 𝟘 ∧
    cnt b (removeSel A i0) + TreeN.one = cnt b A ∧
    (∀ lam f, lam ≠ 𝟘 → lam ≠ 𝟙 → IsEigen (respP A) lam f → ∀ u, f u = 𝟘) :=
  ⟨fun _ hf => respP_ret_kernel_iff A h0 hf, respP_eig_one_iff A,
    by show ind (A i0) ≠ 𝟘; rw [h0]; exact one_ne_zero', cnt_remove A h0,
    fun _ _ h0' h1 h => respP_eig_other A h0' h1 h⟩

/-- `k = 1`: `T_{{i}} = 0` and `P_{{i}} = 0`; the spectrum on the retained child carrier is `{0}`
with multiplicity `1`. -/
theorem respP_single_spec (i : Child b) :
    IsZeroOp (respP (single i)) ∧ ∀ x, InT (single i) x → ∀ u, x u = 𝟘 := by
  refine ⟨mandatory_P_single_zero i, fun x hx u => ?_⟩
  have hl : ∀ l, x (LV.leaf l) = delta i (x (LV.leaf i)) l := fun l => by
    cases Child.decEq l i with
    | isTrue e => rw [e, delta_self]
    | isFalse n => rw [hx.absent l (single_ne n), delta_ne _ n]
  have hi : x (LV.leaf i) = 𝟘 := by
    have e := hx.total
    rw [sumC_congr hl, sumC_delta] at e
    exact e
  cases u with
  | center => exact hx.center
  | leaf l => rw [hl l, hi]; exact delta_cases i l (fun v => v = 𝟘) 𝟘 (fun _ => rfl) (fun _ => rfl)

end LocalStar
end
