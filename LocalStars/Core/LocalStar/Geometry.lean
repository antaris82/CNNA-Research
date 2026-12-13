module

public import LocalStar.Duality

@[expose] public section

/-!
# Effective resistance geometry of the local responses (Task 10, Part VII, Map D)

Resistances are **measured** from the response operator itself: `MeasuredR X p q ρ` says that the
port experiment `X x = e_p − e_q` has a solution and that every solution has voltage drop
`x_p − x_q = ρ` (`measured_unique`).  No target value is stipulated.

* **Center retained** (`R_A`): `R(i, r) = 1` (`measured_R_leaf_center`), `R(i, j) = 2` for
  distinct retained children (`measured_R_leaf_leaf`).  The resistance polarization relative to
  the center is `G_res = I` on `A` (`gram_R_offdiag`, `gram_R_diag`): an **orthogonal simplex**
  with apex at the center, affine dimension `|A|`.
* **Center eliminated** (`P_A`): `R(i, j) = 2` for distinct retained children
  (`measured_P_leaf_leaf`), unchanged by the Schur reduction; the center is no longer a terminal
  (`no_P_center_experiment`).  The polarization relative to a retained base `i₀` is `I + J` on
  `A ∖ {i₀}` (`gram_P_offdiag`, `gram_P_diag`), which is positive definite
  (`quad_IJ_pos`): a **regular simplex** with all edge resistances `2`, affine dimension
  `|A| − 1`.  This is the coordinate Gram `G_coord = I + J`, not the resistance
  Gram of the original center-referenced coordinates.
* An effective edge between two retained children is **not** a primitive edge of the fixed
  tree (`effective_edge_not_primitive`): sibling words are never parent and child.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Measured resistance from a response operator -/

def SolvesExp (X : Op b) (p q : LV b) (x : LV b → QStar) : Prop := ∀ u, act X x u = inj p q u

/-- `ρ` is the measured two-terminal resistance of the response `X` between `p` and `q`. -/
def MeasuredR (X : Op b) (p q : LV b) (ρ : QStar) : Prop :=
  (∃ x, SolvesExp X p q x) ∧ ∀ x, SolvesExp X p q x → x p + -x q = ρ

theorem measured_unique {X : Op b} {p q : LV b} {ρ ρ' : QStar} (h : MeasuredR X p q ρ)
    (h' : MeasuredR X p q ρ') : ρ = ρ' := by
  obtain ⟨x, hx⟩ := h.1
  exact (h.2 x hx).symm.trans (h'.2 x hx)

/-- The difference of two solutions lies in the kernel. -/
theorem sol_diff_kernel {X : Op b} {p q : LV b} {x x' : LV b → QStar} (hx : SolvesExp X p q x)
    (hx' : SolvesExp X p q x') (u : LV b) : act X (fun y => 𝟙 * x y + -𝟙 * x' y) u = 𝟘 := by
  rw [act_lin, hx, hx', one_mul, neg_mul, one_mul, add_neg_cancel]

theorem drop_eq_of_kernel {X : Op b} {p q : LV b} {x x' : LV b → QStar} (hx : SolvesExp X p q x)
    (hx' : SolvesExp X p q x')
    (hk : (∀ u, act X (fun y => 𝟙 * x y + -𝟙 * x' y) u = 𝟘) →
      𝟙 * x p + -𝟙 * x' p = 𝟙 * x q + -𝟙 * x' q) :
    x p + -x q = x' p + -x' q := by
  have e := hk (sol_diff_kernel hx hx')
  rw [one_mul, one_mul, neg_mul, neg_mul, one_mul, one_mul] at e
  have e2 := congrArg (fun z => z + x' p + -x q) e
  show x p + -x q = x' p + -x' q
  have e3 : x p + -x' p + x' p + -x q = x p + -x q := by rw [sub_add_cancel']
  have e4 : x q + -x' q + x' p + -x q = x' p + -x' q := by
    rw [add_comm (x q) (-x' q), add_assoc, add_assoc, add_comm (x' p), ← add_assoc (x q), add_comm (x q),
      add_assoc, ← add_assoc (-x q), neg_add_cancel, zero_add, add_comm]
  rw [← e3, ← e4]
  exact e2

theorem act_ediff (X : Op b) (i j : Child b) (u : LV b) :
    act X (ediff i j) u = X u (LV.leaf i) + -X u (LV.leaf j) := by
  unfold ediff
  rw [act_lin, act_dV, act_dV, one_mul, neg_mul, one_mul]

/-- **Center retained, `R(i, r) = 1`.** -/
theorem measured_R_leaf_center {A : Child b → Bool} {i : Child b} (hi : A i = true) :
    MeasuredR (respR A) (LV.leaf i) LV.center 𝟙 := by
  have hsol : SolvesExp (respR A) (LV.leaf i) LV.center (dV (LV.leaf i)) := by
    intro u
    rw [act_dV]
    cases u with
    | center =>
      show -ind (A i) = dV (LV.leaf i) LV.center + -dV LV.center LV.center
      rw [hi, dV_leaf_center, dV_self, zero_add]
      rfl
    | leaf l =>
      show ind (A l) * delta i 𝟙 l = dV (LV.leaf i) (LV.leaf l) + -dV LV.center (LV.leaf l)
      rw [dV_leaf_leaf, dV_center_leaf, sub_zero']
      cases Child.decEq l i with
      | isTrue e => rw [e, hi, ind_true, one_mul]
      | isFalse n => rw [delta_ne _ n, mul_zero]
  refine ⟨⟨_, hsol⟩, fun x hx => ?_⟩
  rw [drop_eq_of_kernel hx hsol (fun hk => ((respR_kernel A _).mp hk) i hi), dV_self, dV_leaf_center,
    sub_zero']

/-- **Center retained, `R(i, j) = 2`** for distinct retained children. -/
theorem measured_R_leaf_leaf {A : Child b → Bool} {i j : Child b} (hi : A i = true) (hj : A j = true)
    (hij : i ≠ j) : MeasuredR (respR A) (LV.leaf i) (LV.leaf j) (𝟙 + 𝟙) := by
  have hsol : SolvesExp (respR A) (LV.leaf i) (LV.leaf j) (ediff i j) := by
    intro u
    rw [act_ediff]
    cases u with
    | center =>
      show -ind (A i) + - -ind (A j) = dV (LV.leaf i) LV.center + -dV (LV.leaf j) LV.center
      rw [hi, hj, dV_leaf_center, dV_leaf_center, neg_neg]
      show -𝟙 + 𝟙 = (𝟘 : QStar) + -𝟘
      rw [neg_add_cancel, sub_zero']
    | leaf l =>
      show ind (A l) * delta i 𝟙 l + -(ind (A l) * delta j 𝟙 l) =
        dV (LV.leaf i) (LV.leaf l) + -dV (LV.leaf j) (LV.leaf l)
      rw [dV_leaf_leaf, dV_leaf_leaf]
      refine congr (congrArg HAdd.hAdd ?_) ?_
      · cases Child.decEq l i with
        | isTrue e => rw [e, hi, ind_true, one_mul]
        | isFalse n => rw [delta_ne _ n, mul_zero]
      · refine congrArg Neg.neg ?_
        cases Child.decEq l j with
        | isTrue e => rw [e, hj, ind_true, one_mul]
        | isFalse n => rw [delta_ne _ n, mul_zero]
  refine ⟨⟨_, hsol⟩, fun x hx => ?_⟩
  rw [drop_eq_of_kernel hx hsol (fun hk => by
    have hc := (respR_kernel A _).mp hk
    rw [hc i hi, hc j hj])]
  show 𝟙 * dV (LV.leaf i) (LV.leaf i) + -𝟙 * dV (LV.leaf j) (LV.leaf i) +
    -(𝟙 * dV (LV.leaf i) (LV.leaf j) + -𝟙 * dV (LV.leaf j) (LV.leaf j)) = 𝟙 + 𝟙
  rw [dV_self, dV_self, dV_leaf_leaf, dV_leaf_leaf, delta_ne _ hij, delta_ne _ (fun e => hij e.symm),
    mul_zero, mul_zero, add_zero, zero_add, mul_one, mul_one, neg_neg]

theorem inT_ediff {A : Child b → Bool} {i j : Child b} (hi : A i = true) (hj : A j = true) :
    InT A (ediff i j) := by
  refine ⟨?_, fun l hl => ?_, ?_⟩
  · show 𝟙 * dV (LV.leaf i) LV.center + -𝟙 * dV (LV.leaf j) LV.center = 𝟘
    rw [dV_leaf_center, dV_leaf_center, mul_zero, mul_zero, add_zero]
  · show 𝟙 * dV (LV.leaf i) (LV.leaf l) + -𝟙 * dV (LV.leaf j) (LV.leaf l) = 𝟘
    have hli : l ≠ i := fun e => by rw [e, hi] at hl; exact nomatch hl
    have hlj : l ≠ j := fun e => by rw [e, hj] at hl; exact nomatch hl
    rw [dV_leaf_leaf, dV_leaf_leaf, delta_ne _ hli, delta_ne _ hlj, mul_zero, mul_zero, add_zero]
  · show sumC b (fun l => 𝟙 * dV (LV.leaf i) (LV.leaf l) + -𝟙 * dV (LV.leaf j) (LV.leaf l)) = 𝟘
    rw [sumC_congr (fun l => by rw [dV_leaf_leaf, dV_leaf_leaf, one_mul, neg_mul, one_mul]), sumC_sub,
      sumC_delta, sumC_delta, add_neg_cancel]

/-- **Center eliminated, `R(i, j) = 2`**: the Schur reduction preserves the two-terminal
resistance between retained children. -/
theorem measured_P_leaf_leaf {A : Child b → Bool} {i j : Child b} (hi : A i = true) (hj : A j = true)
    (hij : i ≠ j) : MeasuredR (respP A) (LV.leaf i) (LV.leaf j) (𝟙 + 𝟙) := by
  have hsol : SolvesExp (respP A) (LV.leaf i) (LV.leaf j) (ediff i j) := by
    intro u
    rw [act_respP_inT A (inT_ediff hi hj)]
    show 𝟙 * dV (LV.leaf i) u + -𝟙 * dV (LV.leaf j) u = dV (LV.leaf i) u + -dV (LV.leaf j) u
    rw [one_mul, neg_mul, one_mul]
  refine ⟨⟨_, hsol⟩, fun x hx => ?_⟩
  rw [drop_eq_of_kernel hx hsol (fun hk => (respP_kernel A _).mp hk i j hi hj)]
  show 𝟙 * dV (LV.leaf i) (LV.leaf i) + -𝟙 * dV (LV.leaf j) (LV.leaf i) +
    -(𝟙 * dV (LV.leaf i) (LV.leaf j) + -𝟙 * dV (LV.leaf j) (LV.leaf j)) = 𝟙 + 𝟙
  rw [dV_self, dV_self, dV_leaf_leaf, dV_leaf_leaf, delta_ne _ hij, delta_ne _ (fun e => hij e.symm),
    mul_zero, mul_zero, add_zero, zero_add, mul_one, mul_one, neg_neg]

/-- After eliminating the center, no port experiment involves the center. -/
theorem no_P_center_experiment (A : Child b → Bool) (i : Child b) (x : LV b → QStar) :
    ¬ SolvesExp (respP A) (LV.leaf i) LV.center x := by
  intro h
  have e := h LV.center
  rw [act_respP_center] at e
  have e3 : inj (LV.leaf i) LV.center LV.center = -𝟙 := by
    unfold inj
    rw [dV_leaf_center, dV_self, zero_add]
  rw [e3] at e
  exact one_ne_zero' (by rw [← neg_neg (𝟙 : QStar), ← e, neg_zero])

/-! ## Resistance Gram matrices derived from the measurements -/

/-- The resistance polarization `(R(a,x) + R(a,y) − R(x,y)) / 2`. -/
def polar (r1 r2 r3 : QStar) : QStar := inv (𝟙 + 𝟙) * (r1 + r2 + -r3)

theorem polar_val_one : polar (𝟙 : QStar) 𝟙 (𝟙 + 𝟙) = 𝟘 := by
  unfold polar
  rw [add_neg_cancel, mul_zero]

theorem polar_val_diag1 : polar (𝟙 : QStar) 𝟙 𝟘 = 𝟙 := by
  unfold polar
  rw [sub_zero', inv_mul_self two_ne_zero']

theorem polar_val_two : polar (𝟙 + 𝟙 : QStar) (𝟙 + 𝟙) (𝟙 + 𝟙) = 𝟙 := by
  unfold polar
  rw [add_assoc (𝟙 + 𝟙), add_neg_cancel, add_zero, inv_mul_self two_ne_zero']

theorem polar_val_diag2 : polar (𝟙 + 𝟙 : QStar) (𝟙 + 𝟙) 𝟘 = 𝟙 + 𝟙 := by
  unfold polar
  rw [sub_zero', left_distrib, inv_mul_self two_ne_zero']

theorem measured_self (X : Op b) (p : LV b) (h : ∃ x, SolvesExp X p p x) : MeasuredR X p p 𝟘 :=
  ⟨h, fun _ _ => add_neg_cancel _⟩

/-- **`G_res = I` for `R_A`, off-diagonal**: polarization of measured resistances relative to the
center vanishes for distinct retained children. -/
theorem gram_R_offdiag {A : Child b → Bool} {i j : Child b} (hi : A i = true) (hj : A j = true)
    (hij : i ≠ j) {r1 r2 r3 : QStar} (h1 : MeasuredR (respR A) (LV.leaf i) LV.center r1)
    (h2 : MeasuredR (respR A) (LV.leaf j) LV.center r2) (h3 : MeasuredR (respR A) (LV.leaf i) (LV.leaf j) r3) :
    polar r1 r2 r3 = 𝟘 := by
  rw [← measured_unique (measured_R_leaf_center hi) h1, ← measured_unique (measured_R_leaf_center hj) h2,
    ← measured_unique (measured_R_leaf_leaf hi hj hij) h3]
  exact polar_val_one

/-- **`G_res = I` for `R_A`, diagonal.** -/
theorem gram_R_diag {A : Child b → Bool} {i : Child b} (hi : A i = true) {r1 r3 : QStar}
    (h1 : MeasuredR (respR A) (LV.leaf i) LV.center r1) (h3 : MeasuredR (respR A) (LV.leaf i) (LV.leaf i) r3) :
    polar r1 r1 r3 = 𝟙 := by
  have h0 : MeasuredR (respR A) (LV.leaf i) (LV.leaf i) 𝟘 := measured_self _ _ (by
    refine ⟨fun _ => 𝟘, fun u => ?_⟩
    show sumV b (fun w => respR A u w * 𝟘) = dV (LV.leaf i) u + -dV (LV.leaf i) u
    rw [sumV_eq_zero (fun w => mul_zero _), add_neg_cancel])
  rw [← measured_unique (measured_R_leaf_center hi) h1, ← measured_unique h0 h3]
  exact polar_val_diag1

/-- **Regular simplex for `P_A`, off-diagonal**: relative to a retained base `i₀`, the
polarization of measured resistances between distinct `j, l ≠ i₀` equals `1`. -/
theorem gram_P_offdiag {A : Child b → Bool} {i0 j l : Child b} (h0 : A i0 = true) (hj : A j = true)
    (hl : A l = true) (hj0 : j ≠ i0) (hl0 : l ≠ i0) (hjl : j ≠ l) {r1 r2 r3 : QStar}
    (h1 : MeasuredR (respP A) (LV.leaf j) (LV.leaf i0) r1) (h2 : MeasuredR (respP A) (LV.leaf l) (LV.leaf i0) r2)
    (h3 : MeasuredR (respP A) (LV.leaf j) (LV.leaf l) r3) : polar r1 r2 r3 = 𝟙 := by
  rw [← measured_unique (measured_P_leaf_leaf hj h0 hj0) h1, ← measured_unique (measured_P_leaf_leaf hl h0 hl0) h2,
    ← measured_unique (measured_P_leaf_leaf hj hl hjl) h3]
  exact polar_val_two

/-- **Regular simplex for `P_A`, diagonal**: the polarization equals `2`. -/
theorem gram_P_diag {A : Child b → Bool} {i0 j : Child b} (h0 : A i0 = true) (hj : A j = true)
    (hj0 : j ≠ i0) {r1 r3 : QStar} (h1 : MeasuredR (respP A) (LV.leaf j) (LV.leaf i0) r1)
    (h3 : MeasuredR (respP A) (LV.leaf j) (LV.leaf j) r3) : polar r1 r1 r3 = 𝟙 + 𝟙 := by
  have hz : MeasuredR (respP A) (LV.leaf j) (LV.leaf j) 𝟘 := measured_self _ _ (by
    refine ⟨fun _ => 𝟘, fun u => ?_⟩
    show sumV b (fun w => respP A u w * 𝟘) = dV (LV.leaf j) u + -dV (LV.leaf j) u
    rw [sumV_eq_zero (fun w => mul_zero _), add_neg_cancel])
  rw [← measured_unique (measured_P_leaf_leaf hj h0 hj0) h1, ← measured_unique hz h3]
  exact polar_val_diag2

/-- **`I + J` is positive definite** on any nonempty set of coordinates `S`:
`Σ_{j,l∈S} a_j (δ_jl + 1) a_l = Σ_S a_j² + (Σ_S a_j)² > 0` for `a ≠ 0` on `S`. -/
theorem quad_IJ_eq (S : Child b → Bool) (a : Child b → QStar) :
    sumC b (fun j => ind (S j) * a j * sumC b (fun l => (delta j 𝟙 l + 𝟙) * (ind (S l) * a l))) =
      sumC b (fun j => ind (S j) * a j * (ind (S j) * a j)) +
        sumC b (fun j => ind (S j) * a j) * sumC b (fun j => ind (S j) * a j) := by
  rw [← sumC_mul_right, ← sumC_add]
  refine sumC_congr fun j => ?_
  rw [← left_distrib]
  refine congrArg (HMul.hMul _) ?_
  rw [sumC_congr (fun l => by rw [right_distrib, one_mul]), sumC_add, sumC_delta_mul]

theorem quad_IJ_pos (S : Child b → Bool) (a : Child b → QStar) {j0 : Child b} (hj0 : S j0 = true)
    (ha : a j0 ≠ 𝟘) :
    𝟘 < sumC b (fun j => ind (S j) * a j * sumC b (fun l => (delta j 𝟙 l + 𝟙) * (ind (S l) * a l))) := by
  rw [quad_IJ_eq]
  have h1 : 𝟘 < sumC b (fun j => ind (S j) * a j * (ind (S j) * a j)) :=
    sumC_pos (fun j => mul_self_nonneg _) j0 (by
      rw [hj0, ind_true, one_mul]
      exact fun e => ha (eq_zero_of_mul_self_eq_zero e))
  have h2 := mul_self_nonneg (sumC b (fun j => ind (S j) * a j))
  have h3 := add_le_add_left (sumC b (fun j => ind (S j) * a j * (ind (S j) * a j))) h2
  rw [add_zero] at h3
  exact lt_of_lt_of_le h1 h3

/-! ## Effective edges are not primitive edges -/

/-- **An effective edge between two retained children is not a primitive tree edge**: the
sibling words `i :: v` and `j :: v` are never parent and child. -/
theorem effective_edge_not_primitive (v : Word (Child b)) (i j : Child b) :
    ¬ Word.IsParent (i :: v) (j :: v) := by
  intro ⟨c, h⟩
  have h2 : v = i :: v := List.cons.inj h |>.2
  exact word_ne_child v i h2

end LocalStar
end
