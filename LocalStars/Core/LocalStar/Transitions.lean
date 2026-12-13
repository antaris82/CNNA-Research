module

public import LocalStar.Wedge

@[expose] public section

/-!
# Construction transitions: rank-two commutators, chains, the mandatory example (Task 10, Part IV)

* `DualPair u v f₁ f₂`: dual test potentials for a pair of vectors.  Under a dual pair the wedge
  `u ∧ v` has **exactly** the range `span{u, v}` with `u, v` linearly independent, and exactly the
  kernel `{f : ⟨u,f⟩ = ⟨v,f⟩ = 0}` (`wedge_indep`, `wedge_range`, `wedge_kernel`).  This is the
  precise sense of "rank two" used below.
* `R/R`: for nonempty `A ≠ B` an explicit dual pair exists for `(σ_B, σ_A)`, hence
  `[R_B, R_A] = σ_B ∧ σ_A` has rank two in this exact sense (`commRR_range`, `commRR_kernel`,
  `commRR_indep`).
* `R/P`: for `A ∩ B ≠ ∅` and `B ∖ A ≠ ∅` an explicit dual pair exists for `(σ_{A∩B}, w_B)`, hence
  `[R_A, P_B]` has rank two (`commRP_range`, `commRP_kernel`, `commRP_indep`).
* chains `A ⊆ B`: `[R_B, R_A] = 0 ↔ (A = ∅ ∨ A = B)` (`chain_step_zero_iff`), the reversed step is
  the negative (`chain_step_reverse`), and one added child `j` gives `[R_B, R_A] = q_j ∧ σ_A`.
* the mandatory two-child example (`b ≥ 2`, `i ≠ j`): `[R_{i,j}, R_i]` has the explicit entry
  `1` at `(j, i)`, the reversed order has entry `−1`, and `[P_{i,j}, P_i] = 0` with `P_i = 0`.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Linearity of the pairing -/

theorem pair_lin (u f g : LV b → QStar) (a c : QStar) :
    pair u (fun y => a * f y + c * g y) = a * pair u f + c * pair u g := by
  show sumV b (fun y => u y * (a * f y + c * g y)) = a * sumV b (fun y => u y * f y) + c * sumV b (fun y => u y * g y)
  rw [← sumV_mul_left, ← sumV_mul_left, ← sumV_add]
  exact sumV_congr fun y => by rw [left_distrib, mul_left_comm (u y), mul_left_comm (u y)]

theorem pair_lin_left (u v f : LV b → QStar) (a c : QStar) :
    pair (fun y => a * u y + c * v y) f = a * pair u f + c * pair v f := by
  rw [pair_comm, pair_lin, pair_comm f, pair_comm f]

theorem pair_zero_left (f : LV b → QStar) : pair (fun _ => (𝟘 : QStar)) f = 𝟘 :=
  sumV_eq_zero fun _ => zero_mul _

/-! ## Dual pairs and the exact rank-two statement -/

/-- Dual test potentials for `(u, v)`. -/
structure DualPair (u v f₁ f₂ : LV b → QStar) : Prop where
  v1 : pair v f₁ = 𝟙
  u1 : pair u f₁ = 𝟘
  v2 : pair v f₂ = 𝟘
  u2 : pair u f₂ = 𝟙

/-- Linear independence of `u, v` under a dual pair. -/
theorem wedge_indep {u v f₁ f₂ : LV b → QStar} (h : DualPair u v f₁ f₂) {α β : QStar}
    (hz : ∀ x, α * u x + β * v x = 𝟘) : α = 𝟘 ∧ β = 𝟘 := by
  have e : ∀ f, pair (fun x => α * u x + β * v x) f = 𝟘 := fun f => by
    rw [show (fun x => α * u x + β * v x) = fun _ => (𝟘 : QStar) from funext hz]
    exact pair_zero_left f
  have e1 := e f₁
  have e2 := e f₂
  rw [pair_lin_left, h.u1, h.v1, mul_zero, zero_add, mul_one] at e1
  rw [pair_lin_left, h.u2, h.v2, mul_zero, add_zero, mul_one] at e2
  exact ⟨e2, e1⟩

/-- **Exact range** of `u ∧ v` under a dual pair: `span{u, v}`. -/
theorem wedge_range {u v f₁ f₂ : LV b → QStar} (h : DualPair u v f₁ f₂) (g : LV b → QStar) :
    (∃ f, ∀ x, act (wedge u v) f x = g x) ↔ ∃ α β : QStar, ∀ x, g x = α * u x + β * v x := by
  constructor
  · intro ⟨f, hf⟩
    refine ⟨pair v f, -pair u f, fun x => ?_⟩
    rw [← hf, act_wedge, neg_mul, mul_comm (u x), mul_comm (v x)]
  · intro ⟨α, β, hg⟩
    refine ⟨fun y => α * f₁ y + -β * f₂ y, fun x => ?_⟩
    rw [act_wedge, pair_lin, pair_lin, h.v1, h.v2, h.u1, h.u2, mul_one, mul_zero, add_zero,
      mul_zero, zero_add, mul_one, hg, mul_comm (u x), mul_neg, neg_neg, mul_comm (v x)]

/-- **Exact kernel** of `u ∧ v` under a dual pair. -/
theorem wedge_kernel {u v f₁ f₂ : LV b → QStar} (h : DualPair u v f₁ f₂) (f : LV b → QStar) :
    (∀ x, act (wedge u v) f x = 𝟘) ↔ pair u f = 𝟘 ∧ pair v f = 𝟘 := by
  constructor
  · intro hf
    have hz : ∀ x, pair v f * u x + -pair u f * v x = 𝟘 := fun x => by
      rw [← hf x, act_wedge, neg_mul, mul_comm (u x), mul_comm (v x)]
    obtain ⟨h1, h2⟩ := wedge_indep h hz
    refine ⟨?_, h1⟩
    rw [← neg_neg (pair u f), h2, neg_zero]
  · intro ⟨h1, h2⟩ x
    rw [act_wedge, h1, h2, mul_zero, mul_zero, neg_zero, add_zero]

/-- Under a dual pair the wedge is not the zero operator. -/
theorem wedge_not_zero {u v f₁ f₂ : LV b → QStar} (h : DualPair u v f₁ f₂) :
    ¬ IsZeroOp (wedge u v) := by
  intro hz
  have e := (wedge_kernel h f₁).mp (fun x => sumV_eq_zero fun y => by rw [hz x y, zero_mul])
  exact one_ne_zero' (h.v1.symm.trans e.2)

/-! ## Test potentials -/

theorem pair_dV_leaf (u : LV b → QStar) (l : Child b) : pair u (dV (LV.leaf l)) = u (LV.leaf l) := by
  rw [pair_comm]
  exact sumV_dV (LV.leaf l) u

theorem pair_smul (u f : LV b → QStar) (a : QStar) : pair u (fun y => a * f y) = a * pair u f := by
  show sumV b (fun y => u y * (a * f y)) = a * sumV b (fun y => u y * f y)
  rw [← sumV_mul_left]
  exact sumV_congr fun y => mul_left_comm (u y) a (f y)

/-- The test potential `e_j − e_l`. -/
def ediff (j l : Child b) : LV b → QStar := fun y => 𝟙 * dV (LV.leaf j) y + -𝟙 * dV (LV.leaf l) y

theorem pair_ediff (u : LV b → QStar) (j l : Child b) :
    pair u (ediff j l) = u (LV.leaf j) + -u (LV.leaf l) := by
  unfold ediff
  rw [pair_lin, pair_dV_leaf, pair_dV_leaf, one_mul, neg_mul, one_mul]

theorem act_congr {X Y : Op b} (h : ∀ u w, X u w = Y u w) (f : LV b → QStar) (x : LV b) :
    act X f x = act Y f x := sumV_congr fun w => by rw [h x w]

/-! ## `R/R`: exact rank two -/

theorem one_sub_zero' : (𝟙 : QStar) + -𝟘 = 𝟙 := sub_zero' 𝟙

/-- An explicit dual pair for `(σ_B, σ_A)`, for nonempty `A ≠ B`. -/
theorem dualPair_RR {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true)
    (hne : A ≠ B) : ∃ f₁ f₂, DualPair (sigR B) (sigR A) f₁ f₂ := by
  cases exists_diff_or A B with
  | inl h =>
    obtain ⟨l, hAl, hBl⟩ := h
    obtain ⟨i, hBi⟩ := hB
    cases hAi : A i with
    | false =>
      exact ⟨dV (LV.leaf l), dV (LV.leaf i),
        ⟨by rw [pair_dV_leaf]; show ind (A l) = 𝟙; rw [hAl]; rfl,
         by rw [pair_dV_leaf]; show ind (B l) = 𝟘; rw [hBl]; rfl,
         by rw [pair_dV_leaf]; show ind (A i) = 𝟘; rw [hAi]; rfl,
         by rw [pair_dV_leaf]; show ind (B i) = 𝟙; rw [hBi]; rfl⟩⟩
    | true =>
      exact ⟨dV (LV.leaf l), ediff i l,
        ⟨by rw [pair_dV_leaf]; show ind (A l) = 𝟙; rw [hAl]; rfl,
         by rw [pair_dV_leaf]; show ind (B l) = 𝟘; rw [hBl]; rfl,
         by rw [pair_ediff]; show ind (A i) + -ind (A l) = 𝟘; rw [hAi, hAl]; exact add_neg_cancel _,
         by rw [pair_ediff]; show ind (B i) + -ind (B l) = 𝟙; rw [hBi, hBl]; exact one_sub_zero'⟩⟩
  | inr hsub =>
    cases exists_diff_or B A with
    | inl h =>
      obtain ⟨l, hBl, hAl⟩ := h
      obtain ⟨j, hAj⟩ := hA
      have hBj := hsub j hAj
      exact ⟨ediff j l, dV (LV.leaf l),
        ⟨by rw [pair_ediff]; show ind (A j) + -ind (A l) = 𝟙; rw [hAj, hAl]; exact one_sub_zero',
         by rw [pair_ediff]; show ind (B j) + -ind (B l) = 𝟘; rw [hBj, hBl]; exact add_neg_cancel _,
         by rw [pair_dV_leaf]; show ind (A l) = 𝟘; rw [hAl]; rfl,
         by rw [pair_dV_leaf]; show ind (B l) = 𝟙; rw [hBl]; rfl⟩⟩
    | inr hsub' =>
      exfalso
      apply hne
      funext i
      cases hAi : A i with
      | true => exact (hsub i hAi).symm
      | false =>
        cases hBi : B i with
        | false => rfl
        | true => rw [hsub' i hBi] at hAi; exact (nomatch hAi)

/-- **Rank two, range**: for nonempty `A ≠ B`, the range of `[R_B, R_A]` is exactly
`span{σ_B, σ_A}`. -/
theorem commRR_range {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true)
    (hne : A ≠ B) (g : LV b → QStar) :
    (∃ f, ∀ x, act (comm (respR B) (respR A)) f x = g x) ↔
      ∃ α β : QStar, ∀ x, g x = α * sigR B x + β * sigR A x := by
  obtain ⟨f₁, f₂, h⟩ := dualPair_RR hA hB hne
  rw [← wedge_range h g]
  exact ⟨fun ⟨f, hf⟩ => ⟨f, fun x => by rw [← hf, act_congr (comm_respR_wedge A B)]⟩,
    fun ⟨f, hf⟩ => ⟨f, fun x => by rw [← hf, act_congr (comm_respR_wedge A B)]⟩⟩

/-- **Rank two, independence**: `σ_B` and `σ_A` are linearly independent for nonempty `A ≠ B`. -/
theorem commRR_indep {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true)
    (hne : A ≠ B) {α β : QStar} (hz : ∀ x, α * sigR B x + β * sigR A x = 𝟘) : α = 𝟘 ∧ β = 𝟘 := by
  obtain ⟨f₁, f₂, h⟩ := dualPair_RR hA hB hne
  exact wedge_indep h hz

/-- **Rank two, kernel**: `[R_B, R_A] f = 0` iff `⟨σ_B, f⟩ = ⟨σ_A, f⟩ = 0`. -/
theorem commRR_kernel {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true)
    (hne : A ≠ B) (f : LV b → QStar) :
    (∀ x, act (comm (respR B) (respR A)) f x = 𝟘) ↔ pair (sigR B) f = 𝟘 ∧ pair (sigR A) f = 𝟘 := by
  obtain ⟨f₁, f₂, h⟩ := dualPair_RR hA hB hne
  rw [← wedge_kernel h f]
  exact ⟨fun hf x => by rw [← hf x, act_congr (comm_respR_wedge A B)],
    fun hf x => by rw [← hf x, act_congr (comm_respR_wedge A B)]⟩

/-! ## `R/P`: exact rank two -/

theorem pair_wB_leaf (B : Child b → Bool) (l : Child b) :
    pair (wB B) (dV (LV.leaf l)) = -(inv (card b B) * ind (B l)) := pair_dV_leaf _ l

/-- An explicit dual pair for `(σ_{A∩B}, w_B)` when `A ∩ B ≠ ∅` and `B ∖ A ≠ ∅`. -/
theorem dualPair_RP {A B : Child b → Bool} (hI : ∃ i, A i = true ∧ B i = true)
    (hD : ∃ l, B l = true ∧ A l = false) :
    ∃ f₁ f₂, DualPair (sigR (fun i => A i && B i)) (wB B) f₁ f₂ := by
  obtain ⟨i, hAi, hBi⟩ := hI
  obtain ⟨l, hBl, hAl⟩ := hD
  have hk : card (K := QStar) b B ≠ 𝟘 := card_ne_zero hBl
  refine ⟨fun y => -card b B * dV (LV.leaf l) y, ediff i l, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [pair_smul, pair_wB_leaf, hBl, ind_true, mul_one, neg_mul_neg, mul_inv_self hk]
  · rw [pair_smul, pair_dV_leaf]
    show -card b B * ind (A l && B l) = 𝟘
    rw [hAl]
    exact mul_zero _
  · rw [pair_ediff]
    show -(inv (card b B) * ind (B i)) + -(-(inv (card b B) * ind (B l))) = 𝟘
    rw [hBi, hBl]
    exact add_neg_cancel _
  · rw [pair_ediff]
    show ind (A i && B i) + -ind (A l && B l) = 𝟙
    rw [hAi, hBi, hAl]
    exact one_sub_zero'

theorem commRP_range {A B : Child b → Bool} (hI : ∃ i, A i = true ∧ B i = true)
    (hD : ∃ l, B l = true ∧ A l = false) (g : LV b → QStar) :
    (∃ f, ∀ x, act (comm (respR A) (respP B)) f x = g x) ↔
      ∃ α β : QStar, ∀ x, g x = α * sigR (fun i => A i && B i) x + β * wB B x := by
  obtain ⟨f₁, f₂, h⟩ := dualPair_RP hI hD
  rw [← wedge_range h g]
  exact ⟨fun ⟨f, hf⟩ => ⟨f, fun x => by rw [← hf, act_congr (comm_respR_respP_wedge A B)]⟩,
    fun ⟨f, hf⟩ => ⟨f, fun x => by rw [← hf, act_congr (comm_respR_respP_wedge A B)]⟩⟩

theorem commRP_indep {A B : Child b → Bool} (hI : ∃ i, A i = true ∧ B i = true)
    (hD : ∃ l, B l = true ∧ A l = false) {α β : QStar}
    (hz : ∀ x, α * sigR (fun i => A i && B i) x + β * wB B x = 𝟘) : α = 𝟘 ∧ β = 𝟘 := by
  obtain ⟨f₁, f₂, h⟩ := dualPair_RP hI hD
  exact wedge_indep h hz

theorem commRP_kernel {A B : Child b → Bool} (hI : ∃ i, A i = true ∧ B i = true)
    (hD : ∃ l, B l = true ∧ A l = false) (f : LV b → QStar) :
    (∀ x, act (comm (respR A) (respP B)) f x = 𝟘) ↔
      pair (sigR (fun i => A i && B i)) f = 𝟘 ∧ pair (wB B) f = 𝟘 := by
  obtain ⟨f₁, f₂, h⟩ := dualPair_RP hI hD
  rw [← wedge_kernel h f]
  exact ⟨fun hf x => by rw [← hf x, act_congr (comm_respR_respP_wedge A B)],
    fun hf x => by rw [← hf x, act_congr (comm_respR_respP_wedge A B)]⟩

/-! ## Chains of selections -/

/-- **Chain step criterion**: for `A ⊆ B`, `[R_B, R_A] = 0` iff `A = ∅` or `A = B`. -/
theorem chain_step_zero_iff {A B : Child b → Bool} (hAB : ∀ l, A l = true → B l = true) :
    IsZeroOp (comm (respR B) (respR A)) ↔ (∀ i, A i = false) ∨ A = B := by
  constructor
  · intro h
    cases hc : anyC b A with
    | false => exact Or.inl ((anyC_false_iff b A).mp hc)
    | true =>
      obtain ⟨i, hi⟩ := (anyC_true_iff b A).mp hc
      exact Or.inr ((commRR_zero_iff ⟨i, hAB i hi⟩ ⟨i, hi⟩).mp h).symm
  · intro h
    cases h with
    | inl h => exact comm_zero_right (respR_empty A h)
    | inr h => rw [h]; exact comm_self _

/-- For an increasing family of selections `S 0 ⊆ S 1 ⊆ ⋯`, the step commutator
`C_k = [R_{S(k+1)}, R_{S k}]` vanishes iff `S k = ∅` or `S k = S (k+1)`. -/
theorem chain_family_zero_iff (S : TreeN → Child b → Bool)
    (hS : ∀ k l, S k l = true → S (TreeN.succ k) l = true) (k : TreeN) :
    IsZeroOp (comm (respR (S (TreeN.succ k))) (respR (S k))) ↔
      (∀ i, S k i = false) ∨ S k = S (TreeN.succ k) :=
  chain_step_zero_iff (hS k)

/-- The step commutator is the wedge of the added part with the previous selection. -/
theorem chain_family_wedge (S : TreeN → Child b → Bool)
    (hS : ∀ k l, S k l = true → S (TreeN.succ k) l = true) (k : TreeN) (u w : LV b) :
    comm (respR (S (TreeN.succ k))) (respR (S k)) u w =
      wedge (sigR (fun l => S (TreeN.succ k) l && !S k l)) (sigR (S k)) u w :=
  comm_respR_wedge_nested (hS k) u w

/-- Reversing a transition negates its commutator. -/
theorem chain_step_reverse (A B : Child b → Bool) (u w : LV b) :
    comm (respR A) (respR B) u w = -comm (respR B) (respR A) u w := comm_antisymm _ _ u w

/-! ## The mandatory two-child example -/

/-- The singleton selection `{i}`. -/
def single (i : Child b) : Child b → Bool := fun l =>
  match Child.decEq l i with
  | isTrue _ => true
  | isFalse _ => false

/-- The two-element selection `{i, j}`. -/
def pairSel (i j : Child b) : Child b → Bool := fun l => single i l || single j l

theorem single_self (i : Child b) : single i i = true := by
  unfold single
  cases Child.decEq i i with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem single_ne {i l : Child b} (h : l ≠ i) : single i l = false := by
  unfold single
  cases Child.decEq l i with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem single_true {i l : Child b} (h : single i l = true) : l = i := by
  unfold single at h
  cases hd : Child.decEq l i with
  | isTrue e => exact e
  | isFalse _ => rw [hd] at h; exact nomatch h

theorem single_sub_pairSel (i j : Child b) (l : Child b) (h : single i l = true) :
    pairSel i j l = true := by
  show (single i l || single j l) = true
  rw [h]
  rfl

theorem ind_single (i l : Child b) : ind (K := QStar) (single i l) = delta i 𝟙 l := by
  cases Child.decEq l i with
  | isTrue e => rw [e, single_self, delta_self]; rfl
  | isFalse n => rw [single_ne n, delta_ne _ n]; rfl

theorem cnt_single (i : Child b) : cnt b (single i) = TreeN.one := by
  apply natCast_injective (K := QStar)
  show card (K := QStar) b (single i) = _
  rw [natCast_one, card_eq_sum, sumC_congr (ind_single i), sumC_delta]

/-- **Mandatory example, `R`-family**: `[R_{i,j}, R_i]` has the explicit entry `1` at
`(j, i)`; in particular it is nonzero. -/
theorem mandatory_RR_entry {i j : Child b} (hij : i ≠ j) :
    comm (respR (pairSel i j)) (respR (single i)) (LV.leaf j) (LV.leaf i) = 𝟙 := by
  rw [comm_respR_wedge]
  show ind (pairSel i j j) * ind (single i i) + -(ind (single i j) * ind (pairSel i j i)) = 𝟙
  have h1 : pairSel i j j = true := by
    show (single i j || single j j) = true
    rw [single_self]
    cases single i j <;> rfl
  rw [h1, single_self, single_ne (fun e => hij e.symm)]
  show 𝟙 * 𝟙 + -(𝟘 * ind (pairSel i j i)) = 𝟙
  rw [zero_mul, mul_one, sub_zero']

theorem mandatory_RR_nonzero {i j : Child b} (hij : i ≠ j) :
    ∃ u w, comm (respR (pairSel i j)) (respR (single i)) u w ≠ 𝟘 :=
  ⟨_, _, by rw [mandatory_RR_entry hij]; exact one_ne_zero'⟩

/-- **Sign reversal**: the opposite order has entry `−1` at `(j, i)`. -/
theorem mandatory_RR_entry_rev {i j : Child b} (hij : i ≠ j) :
    comm (respR (single i)) (respR (pairSel i j)) (LV.leaf j) (LV.leaf i) = -𝟙 := by
  rw [comm_antisymm, mandatory_RR_entry hij]

/-- **Mandatory example, `P`-family**: `[P_{i,j}, P_i] = 0`. -/
theorem mandatory_PP_zero (i j : Child b) :
    IsZeroOp (comm (respP (pairSel i j)) (respP (single i))) :=
  (isZeroOp_comm_swap _ _).mp (nested_respP_commute (single_sub_pairSel i j))

/-- The first `P`-response of the example is already the zero singleton response. -/
theorem mandatory_P_single_zero (i : Child b) : IsZeroOp (respP (single i)) :=
  respP_singleton _ (cnt_single i)

/-! ## Nested consequences, with exactly their hypotheses -/

/-- `A ⊊ B`, `A ≠ ∅` ⟹ `[R_A, R_B] ≠ 0`. -/
theorem nested_RR_nonzero {A B : Child b → Bool} (hA : ∃ i, A i = true)
    (hAB : ∀ l, A l = true → B l = true) (hne : A ≠ B) : ∃ u w, comm (respR A) (respR B) u w ≠ 𝟘 :=
  nested_respR_noncommute hA hAB hne

/-- `A ⊆ B` ⟹ `[P_A, P_B] = 0` (no nonemptiness needed). -/
theorem nested_PP_zero {A B : Child b → Bool} (hAB : ∀ l, A l = true → B l = true) :
    IsZeroOp (comm (respP A) (respP B)) := nested_respP_commute hAB

end LocalStar
end
