module

public import LocalStar.Census

@[expose] public section

/-!
# Map A — the individual DtN responses: explicit range bases, ranks and the `b = 4` class table

(Task 10, Part III.)

**Ranks in an exact sense.**  Rank is certified by an explicit basis of the exact range:

* `R_A` (center retained): the vectors `q_i = e_i − e_r` (`i ∈ A`) lie in the range
  (`qv_mem_range`), every range vector `g` expands as `g = Σ_{i∈A} g_i q_i`
  (`respR_range_expand`), and the family is linearly independent (`qv_indep`).  Hence the rank of
  `R_A` is `|A|`.
* `P_A` (center eliminated, base `i₀ ∈ A`): the vectors `p_i = e_i − e_{i₀}` (`i ∈ A`, `i ≠ i₀`;
  `p_{i₀} = 0`) lie in the range (`pv_mem_range`), every range vector expands as
  `g = Σ_{i∈A} g_i p_i` (`respP_range_expand`), and the family `{p_i : i ∈ A ∖ {i₀}}` is linearly
  independent (`pv_indep`).  Hence the rank of `P_A` is `|A| − 1`.

**`b = 4` class table** (`class_table_four`): the 31 nonempty configurations distributed by center
retention and number `k` of retained children:

| center | k = 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| retained   | 1 | 4 | 6 | 4 | 1 |
| eliminated | 0 | 4 | 6 | 4 | 1 |

with rank `k` (retained) and `k − 1` (eliminated).  The eliminated `k = 0` configuration is the
empty set, which is not admissible (`configs` contains only nonempty configurations), so its
count is `0`.  The five singleton configurations (center only; one child only) are
distinct labelled configurations with the same zero response (`singletons_count_four`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Center retained: the basis `q_i = e_i − e_r` -/

/-- `q_i = e_i − e_r`. -/
def qv (i : Child b) : LV b → QStar := fun u => dV (LV.leaf i) u + -dV LV.center u

theorem qv_leaf (i l : Child b) : qv i (LV.leaf l) = delta i 𝟙 l := by
  show dV (LV.leaf i) (LV.leaf l) + -dV LV.center (LV.leaf l) = _
  rw [dV_leaf_leaf, dV_center_leaf, sub_zero']

theorem qv_center (i : Child b) : qv i LV.center = -𝟙 := by
  show dV (LV.leaf i) LV.center + -dV LV.center LV.center = _
  rw [dV_leaf_center, dV_self, zero_add]

theorem qv_mem_range {A : Child b → Bool} {i : Child b} (hi : A i = true) :
    ∃ f, ∀ u, act (respR A) f u = qv i u := by
  refine (respR_range A (qv i)).mpr ⟨fun l hl => ?_, ?_⟩
  · have hli : l ≠ i := fun e => by rw [e, hi] at hl; exact nomatch hl
    rw [qv_leaf, delta_ne _ hli]
  · rw [sumV_eq, qv_center, sumC_congr (fun l => qv_leaf i l)]
    show -𝟙 + sumC b (delta i 𝟙) = 𝟘
    rw [sumC_delta, neg_add_cancel]

theorem ind_mul_supp {A : Child b → Bool} {g : LV b → QStar} (hs : ∀ i, A i = false → g (LV.leaf i) = 𝟘)
    (i : Child b) : ind (K := QStar) (A i) * g (LV.leaf i) = g (LV.leaf i) := by
  cases hi : A i with
  | false => rw [hs i hi, ind_false, zero_mul]
  | true => rw [ind_true, one_mul]

/-- **Every range vector of `R_A` is `Σ_{i∈A} g_i q_i`.** -/
theorem respR_range_expand {A : Child b → Bool} {g : LV b → QStar}
    (hg : ∃ f, ∀ u, act (respR A) f u = g u) (u : LV b) :
    g u = sumC b (fun i => ind (A i) * g (LV.leaf i) * qv i u) := by
  obtain ⟨hs, hz⟩ := (respR_range A g).mp hg
  cases u with
  | leaf l =>
    rw [sumC_congr (fun i => by rw [qv_leaf, mul_comm]), sumC_delta_mul', ind_mul_supp hs]
  | center =>
    rw [sumC_congr (fun i => by rw [qv_center, mul_neg, mul_one]), sumC_neg,
      sumC_congr (fun i => ind_mul_supp hs i)]
    rw [sumV_eq] at hz
    have e : g LV.center + sumC b (fun i => g (LV.leaf i)) + -sumC b (fun i => g (LV.leaf i)) =
        -sumC b (fun i => g (LV.leaf i)) := by rw [hz, zero_add]
    rw [← e, add_assoc, add_neg_cancel, add_zero]

/-- **Linear independence of `{q_i : i ∈ A}`.** -/
theorem qv_indep {A : Child b → Bool} {a : Child b → QStar}
    (h : ∀ u, sumC b (fun i => ind (A i) * a i * qv i u) = 𝟘) : ∀ i, A i = true → a i = 𝟘 := by
  intro i hi
  have e := h (LV.leaf i)
  rw [sumC_congr (fun l => by rw [qv_leaf, mul_comm]), sumC_delta_mul', hi, ind_true, one_mul] at e
  exact e

/-! ## Center eliminated: the basis `p_i = e_i − e_{i₀}` -/

/-- `p_i = e_i − e_{i₀}`. -/
def pv (i0 i : Child b) : LV b → QStar := fun u => dV (LV.leaf i) u + -dV (LV.leaf i0) u

theorem pv_self (i0 : Child b) (u : LV b) : pv i0 i0 u = 𝟘 := add_neg_cancel _

theorem pv_leaf (i0 i l : Child b) : pv i0 i (LV.leaf l) = delta i 𝟙 l + -delta i0 𝟙 l := by
  show dV (LV.leaf i) (LV.leaf l) + -dV (LV.leaf i0) (LV.leaf l) = _
  rw [dV_leaf_leaf, dV_leaf_leaf]

theorem pv_center (i0 i : Child b) : pv i0 i LV.center = 𝟘 := by
  show dV (LV.leaf i) LV.center + -dV (LV.leaf i0) LV.center = _
  rw [dV_leaf_center, dV_leaf_center, add_neg_cancel]

theorem pv_mem_range {A : Child b → Bool} {i0 i : Child b} (h0 : A i0 = true) (hi : A i = true) :
    ∃ f, ∀ u, act (respP A) f u = pv i0 i u := by
  refine (respP_range A (pv i0 i)).mpr ⟨pv_center i0 i, fun l hl => ?_, ?_⟩
  · have hli : l ≠ i := fun e => by rw [e, hi] at hl; exact nomatch hl
    have hl0 : l ≠ i0 := fun e => by rw [e, h0] at hl; exact nomatch hl
    rw [pv_leaf, delta_ne _ hli, delta_ne _ hl0, add_neg_cancel]
  · rw [sumV_eq, pv_center, zero_add, sumC_congr (fun l => pv_leaf i0 i l), sumC_sub, sumC_delta,
      sumC_delta, add_neg_cancel]

/-- **Every range vector of `P_A` is `Σ_{i∈A} g_i p_i`** (for any base `i₀`; `p_{i₀} = 0`). -/
theorem respP_range_expand {A : Child b → Bool} (i0 : Child b) {g : LV b → QStar}
    (hg : ∃ f, ∀ u, act (respP A) f u = g u) (u : LV b) :
    g u = sumC b (fun i => ind (A i) * g (LV.leaf i) * pv i0 i u) := by
  obtain ⟨hc, hs, hz⟩ := (respP_range A g).mp hg
  have htot : sumC b (fun i => g (LV.leaf i)) = 𝟘 := by rw [sumV_eq, hc, zero_add] at hz; exact hz
  cases u with
  | leaf l =>
    rw [sumC_congr (fun i => by rw [pv_leaf, left_distrib, mul_neg]), sumC_sub,
      sumC_congr (fun i => mul_comm (ind (A i) * g (LV.leaf i)) (delta i 𝟙 l)), sumC_delta_mul',
      sumC_mul_right, sumC_congr (fun i => ind_mul_supp hs i), htot, zero_mul, neg_zero, add_zero,
      ind_mul_supp hs]
  | center =>
    rw [sumC_congr (fun i => by rw [pv_center, mul_zero]), sumC_zero, hc]

/-- **Linear independence of `{p_i : i ∈ A, i ≠ i₀}`.** -/
theorem pv_indep {A : Child b → Bool} (i0 : Child b) {a : Child b → QStar}
    (h : ∀ u, sumC b (fun i => ind (A i) * a i * pv i0 i u) = 𝟘) :
    ∀ i, A i = true → i ≠ i0 → a i = 𝟘 := by
  intro i hi hi0
  have e := h (LV.leaf i)
  rw [sumC_congr (fun l => by rw [pv_leaf, delta_ne _ hi0, neg_zero, add_zero,
    mul_comm]), sumC_delta_mul', hi, ind_true, one_mul] at e
  exact e

/-! ## The `b = 4` class table -/

/-- Number of admissible (nonempty) configurations with the given center status and number of
retained children. -/
def classCount (v : Bool) (k : TreeN) : TreeN :=
  countP (fun B => (B LV.center == v) && eqN (cnt four (leafSel B)) k) (configs four)

/-- **Center-retained row** `k = 0, …, 4`: `1, 4, 6, 4, 1`. -/
theorem class_table_retained :
    [classCount true TreeN.zero, classCount true TreeN.one, classCount true TreeN.two,
      classCount true three, classCount true four] =
    [TreeN.one, four, six, four, TreeN.one] := by
  decide +kernel

/-- **Center-eliminated row** `k = 0, …, 4`: `0, 4, 6, 4, 1`. -/
theorem class_table_eliminated :
    [classCount false TreeN.zero, classCount false TreeN.one, classCount false TreeN.two,
      classCount false three, classCount false four] =
    [TreeN.zero, four, six, four, TreeN.one] := by
  decide +kernel

/-- **Completeness of the class table**: every admissible configuration has a center status and
`k ≤ 4` retained children, so the ten classes partition the 31 configurations
(`16 + 15 = 31`). -/
theorem class_table_total :
    classCount true TreeN.zero + classCount true TreeN.one + classCount true TreeN.two +
      classCount true three + classCount true four +
      (classCount false TreeN.zero + classCount false TreeN.one + classCount false TreeN.two +
        classCount false three + classCount false four) = countL (configs four) := by
  decide +kernel

end LocalStar
end
