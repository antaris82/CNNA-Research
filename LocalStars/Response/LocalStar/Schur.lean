module

public import LocalStar.DtN

@[expose] public section

/-!
# B6–B8. Schur reduction, preserved resistance and grounding of the DtN response

**Schur formula where its block inverse is justified.**
* *Interior-leaf block.*  The Kirchhoff matrix restricted to interior leaves is the identity
  (`interior_leaf_block`), so its inverse is the identity and the Schur complement is
  `S = L_BB − L_BI L_IB` (`schurLeaves`).  For a center-retained boundary it equals `R_A` on
  retained entries (`schurLeaves_eq_respR`) and hence the harmonic DtN response.
* *Center pivot.*  For nonempty `A`, the remaining center pivot of `R_A` is `k = card A ≠ 0`
  (`respR_pivot_ne_zero`); the single-pivot complement `pivotElim` yields `P_A`
  (`pivotElim_respR`).
* **Stepwise = direct.**  Eliminating first the interior leaves (identity block) and then the
  center (pivot `k`) gives exactly the direct harmonic DtN response of a center-eliminated
  boundary on all retained entries (`stepwise_eq_direct`).  No general Schur associativity is
  claimed.

**Two-terminal resistance is preserved** (`resistance_preserved`): for retained ports `p, q` of a
nonempty boundary, unit-current experiments on the reduced operator have solutions, and every
solution measures the full-star resistance `resistance p q`.

**Grounding.**  The ungrounded response kills constants (`dtn_const`), so no inverse is claimed;
fixing one retained ground makes it injective on the retained boundary
(`dtn_grounded_injective`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-- The interior-leaf block of the Kirchhoff matrix is the identity. -/
theorem interior_leaf_block (i j : Child b) : lapMat (LV.leaf i) (LV.leaf j) = delta j 𝟙 i :=
  lapMat_leaf_leaf i j

/-- Schur complement of the (identity) interior-leaf block. -/
def schurLeaves (B : LV b → Bool) : Op b := fun u w =>
  lapMat u w + -(sumC b (fun i => ind (!(B (LV.leaf i))) *
    (lapMat u (LV.leaf i) * lapMat (LV.leaf i) w)))

theorem ind_add_ind_not (p : Bool) : ind (K := QStar) p + ind (!p) = 𝟙 := by
  cases p
  · exact zero_add _
  · exact add_zero _

theorem natCast_eq_card_add (A : Child b → Bool) :
    natCast (K := QStar) b = card b A + sumC b (fun i => ind (!(A i))) := by
  rw [card_eq_sum, ← sumC_add, ← sumC_one]
  exact sumC_congr fun i => (ind_add_ind_not (A i)).symm

/-- **Schur = harmonic response (center retained)**, on retained entries. -/
theorem schurLeaves_eq_respR {B : LV b → Bool} {u w : LV b}
    (hu : B u = true) (hw : B w = true) : schurLeaves B u w = respR (leafSel B) u w := by
  have zt : ∀ (i j : Child b), B (LV.leaf j) = true →
      ind (K := QStar) (!(B (LV.leaf i))) * delta j 𝟙 i = 𝟘 := fun i j hj =>
    match Child.decEq i j with
    | isTrue e => by rw [e, hj]; exact zero_mul _
    | isFalse ne => by rw [delta_ne _ ne, mul_zero]
  cases u with
  | center =>
    cases w with
    | center =>
      show _ + -(sumC b _) = card b (leafSel B)
      have e : ∀ i, ind (K := QStar) (!(B (LV.leaf i))) *
          (lapMat LV.center (LV.leaf i) * lapMat (LV.leaf i) LV.center) = ind (!(leafSel B i)) :=
        fun i => by rw [lapMat_center_leaf, lapMat_leaf_center, neg_mul_neg, one_mul, mul_one]; rfl
      rw [sumC_congr e, lapMat_center_center, natCast_eq_card_add (leafSel B), add_sub_cancel_right]
    | leaf j =>
      show _ + -(sumC b _) = -ind (B (LV.leaf j))
      have e : ∀ i, ind (K := QStar) (!(B (LV.leaf i))) *
          (lapMat LV.center (LV.leaf i) * lapMat (LV.leaf i) (LV.leaf j)) = 𝟘 := fun i => by
        rw [lapMat_leaf_leaf, mul_left_comm, zt i j hw, mul_zero]
      rw [sumC_eq_zero e, sub_zero', lapMat_center_leaf, hw]
      rfl
  | leaf i =>
    cases w with
    | center =>
      show _ + -(sumC b _) = -ind (B (LV.leaf i))
      have e : ∀ l, ind (K := QStar) (!(B (LV.leaf l))) *
          (lapMat (LV.leaf i) (LV.leaf l) * lapMat (LV.leaf l) LV.center) = 𝟘 := fun l => by
        rw [lapMat_leaf_leaf, delta_comm, ← mul_assoc, zt l i hu, zero_mul]
      rw [sumC_eq_zero e, sub_zero', lapMat_leaf_center, hu]
      rfl
    | leaf j =>
      show _ + -(sumC b _) = ind (B (LV.leaf i)) * delta j 𝟙 i
      have e : ∀ l, ind (K := QStar) (!(B (LV.leaf l))) *
          (lapMat (LV.leaf i) (LV.leaf l) * lapMat (LV.leaf l) (LV.leaf j)) = 𝟘 := fun l => by
        rw [lapMat_leaf_leaf, delta_comm, ← mul_assoc, zt l i hu, zero_mul]
      rw [sumC_eq_zero e, sub_zero', lapMat_leaf_leaf, hu, ind_true, one_mul]

/-- Single-pivot Schur complement eliminating the vertex `x`. -/
def pivotElim (M : Op b) (x : LV b) : Op b := fun u w =>
  M u w + -(M u x * inv (M x x) * M x w)

/-- The center pivot of `R_A` is `k = card A`, nonzero for nonempty `A`. -/
theorem respR_pivot_ne_zero {A : Child b → Bool} {i : Child b} (hi : A i = true) :
    respR A LV.center LV.center ≠ 𝟘 := card_ne_zero hi

/-- **Eliminating the center pivot of `R_A` gives `P_A`.** -/
theorem pivotElim_respR (A : Child b → Bool) (i j : Child b) :
    pivotElim (respR A) LV.center (LV.leaf i) (LV.leaf j) = respP A (LV.leaf i) (LV.leaf j) := by
  show ind (A i) * delta j 𝟙 i + -(-ind (A i) * inv (card b A) * -ind (A j)) =
    ind (A i) * ind (A j) * (delta j 𝟙 i + -inv (card b A))
  cases hi : A i with
  | false =>
    rw [ind_false, zero_mul, zero_mul, zero_mul, neg_zero, zero_mul, zero_mul, neg_zero, add_zero]
  | true =>
    cases hj : A j with
    | false =>
      have hne : i ≠ j := fun e => by rw [e, hj] at hi; exact nomatch hi
      rw [delta_ne _ hne, ind_false, mul_zero, neg_zero, mul_zero, neg_zero, add_zero, zero_mul]
    | true =>
      have e : -(𝟙 : QStar) * inv (card b A) * -𝟙 = inv (card b A) := by
        rw [mul_neg, mul_one, neg_mul, one_mul, neg_neg]
      rw [ind_true, e, one_mul, one_mul, one_mul]

/-- The boundary obtained by additionally retaining the center. -/
def withCenter (B : LV b → Bool) : LV b → Bool
  | LV.center => true
  | LV.leaf i => B (LV.leaf i)

/-- **Stepwise elimination = direct harmonic elimination** (center-eliminated boundary): first
eliminate the interior leaves (identity block), then the center (pivot `k ≠ 0`). -/
theorem stepwise_eq_direct {B : LV b → Bool} (hB : BNonempty B) (hc : B LV.center = false)
    {i j : Child b} (hi : B (LV.leaf i) = true) (hj : B (LV.leaf j) = true) :
    schurLeaves (withCenter B) LV.center LV.center ≠ 𝟘 ∧
    pivotElim (schurLeaves (withCenter B)) LV.center (LV.leaf i) (LV.leaf j) =
      dtnMat B (LV.leaf i) (LV.leaf j) := by
  have hS : ∀ u w, withCenter B u = true → withCenter B w = true →
      schurLeaves (withCenter B) u w = respR (leafSel B) u w := fun u w hu hw =>
    schurLeaves_eq_respR (B := withCenter B) hu hw
  obtain ⟨i0, hi0⟩ := leafSel_nonempty hB hc
  refine ⟨?_, ?_⟩
  · rw [hS _ _ rfl rfl]
    exact respR_pivot_ne_zero hi0
  · show schurLeaves (withCenter B) (LV.leaf i) (LV.leaf j) +
      -(schurLeaves (withCenter B) (LV.leaf i) LV.center *
        inv (schurLeaves (withCenter B) LV.center LV.center) *
        schurLeaves (withCenter B) LV.center (LV.leaf j)) = _
    have hi' : withCenter B (LV.leaf i) = true := hi
    have hj' : withCenter B (LV.leaf j) = true := hj
    rw [hS _ _ hi' hj', hS _ _ hi' rfl, hS _ _ rfl rfl, hS _ _ rfl hj', dtnMat_center_eliminated hc]
    exact pivotElim_respR (leafSel B) i j

/-! ## Preserved two-terminal resistance -/

theorem act_sub (X : Op b) (f g : LV b → QStar) (u : LV b) :
    act X (fun x => f x + -g x) u = act X f u + -act X g u := by
  unfold act
  rw [← sumV_sub]
  exact sumV_congr fun w => mul_sub _ _ _

/-- Every (ungrounded) solution of `L U = J` measures the grounded voltage drops. -/
theorem drop_of_solution {J U : LV b → QStar} (hU : ∀ x, lap U x = J x) (p q : LV b) :
    U p + -U q = groundedSolve J p + -groundedSolve J q := by
  have h1 : ∀ x, lap (fun y => U y + -U LV.center) x = J x := fun x => by
    have e := lap_sub U (fun _ => U LV.center) x
    rw [lap_const, sub_zero', hU] at e
    exact e
  have hg : IsGroundedSolution J (fun y => U y + -U LV.center) := ⟨h1, add_neg_cancel _⟩
  have e := grounded_unique hg
  rw [← e]
  exact (sub_sub_sub_cancel (U p) (U q) (U LV.center)).symm

theorem inj_int {p q x : LV b} {B : LV b → Bool} (hp : B p = true) (hq : B q = true)
    (hx : B x = false) : inj p q x = 𝟘 := by
  have hxp : x ≠ p := fun e => by rw [e, hp] at hx; exact nomatch hx
  have hxq : x ≠ q := fun e => by rw [e, hq] at hx; exact nomatch hx
  unfold inj
  rw [dV_ne hxp, dV_ne hxq, add_neg_cancel]

/-- **Harmonic elimination preserves the two-terminal resistance between retained ports.** -/
theorem resistance_preserved {B : LV b → Bool} (hB : BNonempty B) {p q : LV b}
    (hp : B p = true) (hq : B q = true) :
    (∃ f, ∀ x, B x = true → dtn B f x = inj p q x) ∧
    ∀ f, (∀ x, B x = true → dtn B f x = inj p q x) → f p + -f q = resistance p q := by
  refine ⟨⟨groundedSolve (inj p q), fun x hx => ?_⟩, fun f hf => ?_⟩
  · have hsol := (groundedSolve_spec (inj_balanced p q)).1
    have hH : IsHarmonicExt B (groundedSolve (inj p q)) (groundedSolve (inj p q)) :=
      ⟨fun _ _ => rfl, fun y hy => by rw [hsol y, inj_int hp hq hy]⟩
    rw [dtn_bdry _ hx, ← harmExt_unique hB hH, hsol x]
  · have hH := harmExt_spec hB f
    have hL : ∀ x, lap (harmExt B f) x = inj p q x := fun x => by
      cases h : B x with
      | true => rw [← dtn_bdry f h, hf x h]
      | false => rw [hH.2 x h, inj_int hp hq h]
    have e := drop_of_solution hL p q
    rw [harmExt_bdry f hp, harmExt_bdry f hq] at e
    exact e

/-! ## Grounding -/

/-- The ungrounded response kills constants: no inverse exists without grounding. -/
theorem dtn_const (B : LV b → Bool) (a : QStar) (u : LV b) : dtn B (fun _ => a) u = 𝟘 := by
  rw [dtn_eq_act_nf]
  revert u
  cases hc : B LV.center with
  | true =>
    rw [nf_retained hc]
    exact (respR_kernel _ _).mpr (fun _ _ => rfl)
  | false =>
    rw [nf_eliminated hc]
    exact (respP_kernel _ _).mpr (fun _ _ _ _ => rfl)

/-- **Grounded injectivity**: with one retained ground `g`, the reduced response determines the
boundary data on all retained ports. -/
theorem dtn_grounded_injective {B : LV b → Bool} {g : LV b} (hg : B g = true)
    (f f' : LV b → QStar) (h : ∀ x, B x = true → dtn B f x = dtn B f' x) (h0 : f g = f' g) :
    ∀ x, B x = true → f x = f' x := by
  let D : LV b → QStar := fun x => f x + -f' x
  have hD : ∀ u, act (nf B) D u = 𝟘 := fun u => by
    cases hu : B u with
    | true =>
      rw [act_sub, ← dtn_eq_act_nf, ← dtn_eq_act_nf, h u hu, add_neg_cancel]
    | false => rw [← dtn_eq_act_nf, dtn_int D hu]
  have hDg : D g = 𝟘 := (sub_eq_zero_iff _ _).mpr h0
  intro x hx
  apply (sub_eq_zero_iff _ _).mp
  show D x = 𝟘
  cases hc : B LV.center with
  | true =>
    rw [nf_retained hc] at hD
    have hk := (respR_kernel _ _).mp hD
    have hr : D LV.center = 𝟘 := by
      cases g with
      | center => exact hDg
      | leaf i => rw [← hk i hg]; exact hDg
    cases x with
    | center => exact hr
    | leaf i => rw [hk i hx, hr]
  | false =>
    rw [nf_eliminated hc] at hD
    have hk := (respP_kernel _ _).mp hD
    cases x with
    | center => rw [hc] at hx; exact nomatch hx
    | leaf i =>
      cases g with
      | center => rw [hc] at hg; exact nomatch hg
      | leaf j => rw [hk i j hx hg]; exact hDg

end LocalStar
end
