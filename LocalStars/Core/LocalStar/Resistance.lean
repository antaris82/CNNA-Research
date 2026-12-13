module

public import LocalStar.Kirchhoff

@[expose] public section

/-!
# A3–A5. Port experiments, measured resistance and the three Gram-type forms

**Port experiments.**  An experiment is an explicit injection vector `J : LV b → QStar`; a
potential `U` answers it, grounded at the center, when `L(U) = J` and `U_r = 0`
(`IsGroundedSolution`).  We prove that such an answer exists iff `J` is balanced and that it is
unique (`groundedSolve` is the unique answer).  The measured resistance between ports `p, q` is
the voltage drop `U_p − U_q` of the answer to the unit-current injection
`inj p q = e_p − e_q`; its values `R(r,c) = 1`, `R(c,d) = 2` (`c ≠ d`) and `R(c,c) = 0` are
**theorems** computed from the Kirchhoff equations, not stipulations.

**Gram-type forms, kept separate.**
* `gramRes c d = (R(r,c) + R(r,d) − R(c,d))/2` — the resistance-polarization Gram on child
  coefficient vectors; it equals `δ_cd` (identity);
* `gramCoord c d = ⟨e_c − e_r, e_c − e_r⟩` — the Gram of the incidence vectors in the
  vertex-potential carrier `LV b` with the pairing `pair`; it equals `δ_cd + 1` (`I + J`);
* `lapMat` — the Kirchhoff matrix in the vertex basis; its child block (the center-grounded
  Kirchhoff form) is the identity.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Vertex basis -/

/-- The unit vector of the local vertex `p`. -/
def dV (p x : LV b) : QStar :=
  match LV.decEq x p with
  | isTrue _ => 𝟙
  | isFalse _ => 𝟘

theorem dV_eq {p x : LV b} (h : x = p) : dV p x = 𝟙 := by
  unfold dV
  cases LV.decEq x p with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem dV_ne {p x : LV b} (h : x ≠ p) : dV p x = 𝟘 := by
  unfold dV
  cases LV.decEq x p with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem dV_self (p : LV b) : dV p p = 𝟙 := dV_eq rfl

theorem dV_center_leaf (i : Child b) : dV LV.center (LV.leaf i) = 𝟘 :=
  dV_ne (fun h => LV.center_ne_leaf i h.symm)

theorem dV_leaf_center (j : Child b) : dV (LV.leaf j) LV.center = 𝟘 :=
  dV_ne (LV.center_ne_leaf j)

theorem dV_leaf_leaf (j i : Child b) : dV (LV.leaf j) (LV.leaf i) = delta j 𝟙 i :=
  match Child.decEq i j with
  | isTrue h => by rw [h, dV_self, delta_self]
  | isFalse h => by rw [dV_ne (fun e => h (LV.leaf_injective e)), delta_ne _ h]

theorem dV_symm (p x : LV b) : dV p x = dV x p :=
  match LV.decEq x p with
  | isTrue h => by rw [h]
  | isFalse h => by rw [dV_ne h, dV_ne (fun e => h e.symm)]

/-- Sifting over the local carrier. -/
theorem sumV_dV (p : LV b) (f : LV b → QStar) : sumV b (fun x => dV p x * f x) = f p := by
  rw [sumV_eq]
  cases p with
  | center =>
    rw [dV_self, one_mul, sumC_congr (g := fun _ => 𝟘) (fun i => by rw [dV_center_leaf, zero_mul]),
      sumC_zero, add_zero]
  | leaf j =>
    rw [dV_leaf_center, zero_mul, zero_add]
    rw [sumC_congr (g := fun i => delta j (f (LV.leaf j)) i)
      (fun i => by rw [dV_leaf_leaf, mul_comm]; exact mul_delta (fun i => f (LV.leaf i)) j i)]
    exact sumC_delta b j _

/-- The Kirchhoff matrix in the vertex basis: `lapMat x y = L(e_y)_x`. -/
def lapMat (x y : LV b) : QStar := lap (dV y) x

theorem lapMat_center_center : lapMat (b := b) LV.center LV.center = natCast b := by
  unfold lapMat
  rw [lap_center]
  have e : ∀ c, volt (b := b) (dV LV.center) c = -𝟙 := fun c => by
    unfold volt
    rw [dV_center_leaf, dV_self, zero_add]
  rw [sumC_congr e, sumC_neg, sumC_one, neg_neg]

theorem lapMat_leaf_center (i : Child b) : lapMat (LV.leaf i) LV.center = -𝟙 := by
  unfold lapMat
  rw [lap_leaf]
  unfold volt
  rw [dV_center_leaf, dV_self, zero_add]

theorem lapMat_center_leaf (j : Child b) : lapMat LV.center (LV.leaf j) = -𝟙 := by
  unfold lapMat
  rw [lap_center]
  have e : ∀ c, volt (dV (LV.leaf j)) c = delta j 𝟙 c := fun c => by
    unfold volt
    rw [dV_leaf_leaf, dV_leaf_center, sub_zero']
  rw [sumC_congr e, sumC_delta]

theorem lapMat_leaf_leaf (i j : Child b) : lapMat (LV.leaf i) (LV.leaf j) = delta j 𝟙 i := by
  unfold lapMat
  rw [lap_leaf]
  unfold volt
  rw [dV_leaf_leaf, dV_leaf_center, sub_zero']

/-- `L` acts by its matrix. -/
theorem lap_eq_lapMat (U : LV b → QStar) (x : LV b) :
    lap U x = sumV b (fun y => lapMat x y * U y) := by
  have hU : U = fun z => sumV b (fun y => U y * dV y z) := funext fun z => by
    rw [sumV_congr (fun y => by rw [dV_symm, mul_comm]), sumV_dV]
  have key : ∀ (W : LV b → QStar) (x : LV b),
      lap (fun z => sumV b (fun y => W y * dV y z)) x = sumV b (fun y => W y * lapMat x y) := by
    intro W x
    have hv : ∀ c, volt (fun z => sumV b (fun y => W y * dV y z)) c =
        sumV b (fun y => W y * volt (dV y) c) := fun c => by
      unfold volt
      rw [← sumV_sub]
      exact sumV_congr fun y => (mul_sub _ _ _).symm
    cases x with
    | center =>
      rw [lap_center, sumC_congr hv, sumC_sumV_swap]
      show _ = sumV b (fun y => W y * lap (dV y) LV.center)
      rw [← sumV_neg]
      refine sumV_congr fun y => ?_
      rw [lap_center, sumC_mul_left, mul_neg]
    | leaf c =>
      rw [lap_leaf, hv]
      exact sumV_congr fun y => by rw [lapMat, lap_leaf]
  rw [hU, key]
  refine sumV_congr fun y => ?_
  rw [mul_comm, ← hU]

/-! ## Port experiments -/

/-- Unit-current injection: `+1` at `p`, `−1` at `q`, zero elsewhere. -/
def inj (p q : LV b) (x : LV b) : QStar := dV p x + -dV q x

/-- Kirchhoff solvability condition: the injected currents balance. -/
def Balanced (J : LV b → QStar) : Prop := sumV b J = 𝟘

/-- `U` answers the experiment `J` with the center as selected ground. -/
def IsGroundedSolution (J U : LV b → QStar) : Prop := (∀ x, lap U x = J x) ∧ U LV.center = 𝟘

/-- The explicit grounded answer: `U_r = 0`, `U_c = J_c`. -/
def groundedSolve (J : LV b → QStar) : LV b → QStar
  | LV.center => 𝟘
  | LV.leaf c => J (LV.leaf c)

theorem balanced_of_solution {J U : LV b → QStar} (h : IsGroundedSolution J U) : Balanced J := by
  unfold Balanced
  rw [← sumV_congr h.1]
  exact net_current_zero U

theorem volt_groundedSolve (J : LV b → QStar) (c : Child b) :
    volt (groundedSolve J) c = J (LV.leaf c) := sub_zero' _

/-- **Existence** of the grounded answer for every balanced injection. -/
theorem groundedSolve_spec {J : LV b → QStar} (hJ : Balanced J) :
    IsGroundedSolution J (groundedSolve J) := by
  refine ⟨fun x => ?_, rfl⟩
  cases x with
  | center =>
    rw [lap_center, sumC_congr (volt_groundedSolve J)]
    exact (add_eq_zero_iff_eq_neg hJ).symm
  | leaf c => rw [lap_leaf, volt_groundedSolve]

/-- **Grounded uniqueness**. -/
theorem grounded_unique {J U : LV b → QStar} (h : IsGroundedSolution J U) :
    U = groundedSolve J := funext fun x => by
  cases x with
  | center => exact h.2
  | leaf c =>
    have h2 := h.1 (LV.leaf c)
    rw [lap_leaf] at h2
    unfold volt at h2
    rw [h.2, sub_zero'] at h2
    exact h2

theorem inj_balanced (p q : LV b) : Balanced (inj p q) := by
  unfold Balanced inj
  rw [sumV_sub]
  have e : ∀ p : LV b, sumV b (dV p) = 𝟙 := fun p => by
    rw [← sumV_dV p (fun _ => 𝟙)]
    exact sumV_congr fun x => (mul_one _).symm
  rw [e, e, add_neg_cancel]

/-- The **measured resistance**: the voltage drop `U_p − U_q` of the grounded answer to the
unit-current injection `e_p − e_q`. -/
def resistance (p q : LV b) : QStar :=
  groundedSolve (inj p q) p + -groundedSolve (inj p q) q

/-- Every answer to the unit-current experiment (with the center grounded) measures the same
drop, namely `resistance p q`; and an answer exists. -/
theorem resistance_measured (p q : LV b) :
    IsGroundedSolution (inj p q) (groundedSolve (inj p q)) ∧
    ∀ U, IsGroundedSolution (inj p q) U → U p + -U q = resistance p q :=
  ⟨groundedSolve_spec (inj_balanced p q), fun U h => by rw [grounded_unique h]; rfl⟩

/-- The unit-current injection between a child and the center: `J_c = +1`, `J_r = −1`. -/
theorem inj_leaf_center (c : Child b) :
    inj (LV.leaf c) LV.center LV.center = -𝟙 ∧ inj (LV.leaf c) LV.center (LV.leaf c) = 𝟙 ∧
    ∀ i, i ≠ c → inj (LV.leaf c) LV.center (LV.leaf i) = 𝟘 := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · unfold inj
    rw [dV_leaf_center, dV_self, zero_add]
  · unfold inj
    rw [dV_self, dV_center_leaf, sub_zero']
  · unfold inj
    rw [dV_leaf_leaf, delta_ne _ hi, dV_center_leaf, add_neg_cancel]

/-- The unit-current injection between two distinct children: `J_c = +1`, `J_d = −1`, `J_r = 0`. -/
theorem inj_leaf_leaf {c d : Child b} (hcd : c ≠ d) :
    inj (LV.leaf c) (LV.leaf d) LV.center = 𝟘 ∧ inj (LV.leaf c) (LV.leaf d) (LV.leaf c) = 𝟙 ∧
    inj (LV.leaf c) (LV.leaf d) (LV.leaf d) = -𝟙 ∧
    ∀ i, i ≠ c → i ≠ d → inj (LV.leaf c) (LV.leaf d) (LV.leaf i) = 𝟘 := by
  refine ⟨?_, ?_, ?_, fun i hi hi' => ?_⟩
  · unfold inj
    rw [dV_leaf_center, dV_leaf_center, add_neg_cancel]
  · unfold inj
    rw [dV_self, dV_leaf_leaf, delta_ne _ hcd, sub_zero']
  · unfold inj
    rw [dV_self, dV_leaf_leaf, delta_ne _ (fun e => hcd e.symm), zero_add]
  · unfold inj
    rw [dV_leaf_leaf, dV_leaf_leaf, delta_ne _ hi, delta_ne _ hi', add_neg_cancel]

/-- **`R(r,c) = 1`.** -/
theorem resistance_center_leaf (c : Child b) : resistance (LV.leaf c) LV.center = 𝟙 := by
  show inj (LV.leaf c) LV.center (LV.leaf c) + -𝟘 = 𝟙
  rw [sub_zero', (inj_leaf_center c).2.1]

/-- **`R(c,d) = 2`** for distinct children. -/
theorem resistance_leaf_leaf {c d : Child b} (hcd : c ≠ d) :
    resistance (LV.leaf c) (LV.leaf d) = 𝟙 + 𝟙 := by
  show inj (LV.leaf c) (LV.leaf d) (LV.leaf c) + -inj (LV.leaf c) (LV.leaf d) (LV.leaf d) = _
  rw [(inj_leaf_leaf hcd).2.1, (inj_leaf_leaf hcd).2.2.1, neg_neg]

/-- **`R(c,c) = 0`** (treated separately: the injection vanishes). -/
theorem resistance_self (p : LV b) : resistance p p = 𝟘 := add_neg_cancel _

/-- The measured resistance is symmetric in the two orientations used here. -/
theorem resistance_center_leaf_symm (c : Child b) :
    resistance LV.center (LV.leaf c) = 𝟙 := by
  show 𝟘 + -inj LV.center (LV.leaf c) (LV.leaf c) = 𝟙
  unfold inj
  rw [dV_center_leaf, dV_self, zero_add, zero_add, neg_neg]

/-! ## A4. Resistance polarization Gram -/

/-- The resistance-polarization form `(R(r,c) + R(r,d) − R(c,d)) / 2`. -/
def gramRes (c d : Child b) : QStar :=
  (resistance (LV.leaf c) LV.center + resistance (LV.leaf d) LV.center +
    -resistance (LV.leaf c) (LV.leaf d)) * inv (𝟙 + 𝟙)

/-- The divisor `2` is nonzero in `QStar`. -/
theorem gramRes_divisor_ne_zero : (𝟙 + 𝟙 : QStar) ≠ 𝟘 := two_ne_zero'

/-- **`G_res = I`.** -/
theorem gramRes_eq_delta (c d : Child b) : gramRes c d = delta d 𝟙 c := by
  unfold gramRes
  rw [resistance_center_leaf, resistance_center_leaf]
  match Child.decEq c d with
  | isTrue h =>
    rw [h, resistance_self, delta_self, sub_zero']
    exact mul_inv_self two_ne_zero'
  | isFalse h =>
    rw [resistance_leaf_leaf h, add_neg_cancel, zero_mul, delta_ne _ h]

/-- The quadratic form of `G_res` on a child coefficient vector. -/
def gramResQuad (a : Child b → QStar) : QStar :=
  sumC b (fun c => sumC b (fun d => a c * gramRes c d * a d))

theorem gramResQuad_eq (a : Child b → QStar) : gramResQuad a = sumC b (fun c => a c * a c) := by
  unfold gramResQuad
  refine sumC_congr fun c => ?_
  have e : ∀ d, a c * gramRes c d * a d = delta c (a c * a c) d := fun d => by
    rw [gramRes_eq_delta]
    match Child.decEq d c with
    | isTrue h => rw [h, delta_self, delta_self, mul_one]
    | isFalse h => rw [delta_ne _ (fun e => h e.symm), delta_ne _ h, mul_zero, zero_mul]
  rw [sumC_congr e, sumC_delta]

/-- **Positive definiteness of `G_res`** on every child coefficient vector having a nonzero
entry (this witness is required; for arity zero there is no such vector). -/
theorem gramRes_pos_def (a : Child b → QStar) (h : ∃ c, a c ≠ 𝟘) : 𝟘 < gramResQuad a := by
  obtain ⟨c, hc⟩ := h
  rw [gramResQuad_eq]
  exact sumC_pos (fun c => mul_self_nonneg (a c)) c (fun e => hc (eq_zero_of_mul_self_eq_zero e))

/-! ## A5. The coordinate (incidence) Gram, kept separate -/

/-- The incidence vector `e_c − e_r` of the star edge along `c`, in the vertex carrier. -/
def incVec (c : Child b) : LV b → QStar := inj (LV.leaf c) LV.center

/-- The coordinate Gram of incidence vectors, with respect to the vertex pairing on `LV b`. -/
def gramCoord (c d : Child b) : QStar := pair (incVec c) (incVec d)

/-- **`G_coord = I + J`** on the vertex-potential carrier. -/
theorem gramCoord_eq (c d : Child b) : gramCoord c d = delta d 𝟙 c + 𝟙 := by
  unfold gramCoord pair sumV
  have h0 : ∀ e : Child b, incVec e LV.center = -𝟙 := fun e => (inj_leaf_center e).1
  have hl : ∀ e i : Child b, incVec e (LV.leaf i) = delta e 𝟙 i := fun e i => by
    unfold incVec inj
    rw [dV_leaf_leaf, dV_center_leaf, sub_zero']
  show incVec c LV.center * incVec d LV.center +
    sumC b (fun i => incVec c (LV.leaf i) * incVec d (LV.leaf i)) = _
  rw [h0, h0, neg_mul_neg, one_mul, add_comm]
  refine congrArg (· + 𝟙) ?_
  rw [sumC_congr (fun i => by rw [hl, hl, mul_delta])]
  rw [sumC_delta]
  match Child.decEq c d with
  | isTrue h => rw [h]
  | isFalse h => rw [delta_ne _ h, delta_ne _ (fun e => h e.symm)]

/-- The center-grounded Kirchhoff form (child block of `lapMat`) is the identity, i.e. it agrees
with `G_res`; both differ from `G_coord = I + J` on the diagonal (`1 ≠ 2`). -/
theorem gram_comparison (c : Child b) :
    lapMat (LV.leaf c) (LV.leaf c) = gramRes c c ∧ gramRes c c = 𝟙 ∧ gramCoord c c = 𝟙 + 𝟙 ∧
    gramRes c c ≠ gramCoord c c := by
  have h1 : gramRes c c = 𝟙 := by rw [gramRes_eq_delta, delta_self]
  have h2 : gramCoord c c = 𝟙 + 𝟙 := by rw [gramCoord_eq, delta_self]
  refine ⟨by rw [lapMat_leaf_leaf, delta_self, h1], h1, h2, ?_⟩
  rw [h1, h2]
  intro e
  have e2 : (𝟙 : QStar) + 𝟘 = 𝟙 + 𝟙 := by rw [add_zero]; exact e
  exact one_ne_zero' (add_left_cancel e2).symm

end LocalStar
end
