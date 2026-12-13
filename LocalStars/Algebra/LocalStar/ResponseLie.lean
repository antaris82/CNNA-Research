module

public import LocalStar.ZornObstruction
public import LocalStar.HistoryStarComposition

@[expose] public section

/-!
# Task 35, Phase D1 — Lie structure of the response-operator commutators

**Carriers.**  `Op b = LV b → LV b → QStar` (the labelled local star, `b + 1` vertices) and
`UOp b = UV b → UV b → QStar` (the explicit two-star union, `2b + 1` vertices), with the established
finite matrix products `opMul` / `umul` (finite sums `sumV` / `sumU`) and commutators `comm` / `ucomm`.

**Lie algebra laws.**  `comm` is additive and `QStar`-bilinear (`comm_add_left`, `comm_add_right`,
`comm_smul_left`, `comm_smul_right`; additivity reused from `HistoryIncrements`), alternating (`comm_self`, Task 1) and antisymmetric
(`comm_antisymm`), and satisfies the **Jacobi identity** (`comm_jacobi`), derived from the
associativity `opMul_assoc` (Task 33, `ZornObstruction`) through the explicit expansion
`comm_comm_eq`.  The two-star carrier gets the same treatment: `umul_assoc` (new),
`ucomm_comm_eq`, `ucomm_jacobi` (antisymmetry `ucomm_antisymm` and `uSub` reused).

**Response families are not bracket closed.**  Commutators of symmetric operators are skew
(`comm_skew`); a symmetric and skew operator vanishes (`symm_skew_zero`).  Hence the linear span of
the symmetric response family `RespFam` (all `respR A`, `respP A`) consists of symmetric operators
(`linSpan_symm`) and does **not** contain the nonzero commutator `[R_A, R_B]` (`A ≠ B` nonempty,
`resp_span_not_closed`), although that commutator lies in the generated Lie algebra
`LieGen RespFam` (`lieGen_comm`).  The generated Lie algebra (`LieGen`, inductive closure under
`0`, `+`, scaling and brackets) and the span of first commutators (`FirstComm`) are kept distinct:
`FirstComm S ⊆ LieGen S` (`firstComm_sub_lieGen`), first commutators of a symmetric family are skew
(`firstComm_skew`); no equality between `FirstComm` and `LieGen` is claimed.

**Controls.**  `b = 0`: all commutators vanish (`comm_zero_arity`).  `b = 1`: the two-star
commutator `C₁₂` vanishes while `C₁₀`, `C₂₀` do not (`growth_comm_one`).  `b = 2, 4`: nested distinct
`R`-responses do not commute, nested `P`-responses commute (`resp_controls_two`,
`resp_controls_four`).
-/

open CSR CRing TField TOField

namespace LocalStar

open PolyId Zorn Origin

section OpLie
variable {b : TreeN}

def opSmul (c : QStar) (X : Op b) : Op b := fun u w => c * X u w

theorem opMul_smul_left (c : QStar) (X Y : Op b) (u w : LV b) :
    opMul (opSmul c X) Y u w = c * opMul X Y u w := by
  show sumV b (fun x => (c * X u x) * Y x w) = c * sumV b (fun x => X u x * Y x w)
  rw [← sumV_mul_left]
  exact sumV_congr fun x => mul_assoc _ _ _

theorem opMul_smul_right (c : QStar) (X Y : Op b) (u w : LV b) :
    opMul X (opSmul c Y) u w = c * opMul X Y u w := by
  show sumV b (fun x => X u x * (c * Y x w)) = c * sumV b (fun x => X u x * Y x w)
  rw [← sumV_mul_left]
  exact sumV_congr fun x => mul_left_comm _ _ _

def r4 : PE := vv i0
def r4b : PE := vv i1
def r4e : PE := vv i4

theorem c_sm2 : polyCheck (r4e * r4 + -(r4e * r4b)) (r4e * (r4 + -r4b)) = true := by decide +kernel

theorem sm2 (a b e : QStar) : e * a + -(e * b) = e * (a + -b) :=
  polyCheck_sound (lookup [a, b, 𝟘, 𝟘, e]) c_sm2

/-- **Bilinearity** of the commutator (additivity: the existing `comm_add_left`, `comm_add_right` of `HistoryIncrements`). -/
theorem comm_smul_left (c : QStar) (X Y : Op b) (u w : LV b) : comm (opSmul c X) Y u w = c * comm X Y u w := by
  show opMul (opSmul c X) Y u w + -opMul Y (opSmul c X) u w = _
  rw [opMul_smul_left, opMul_smul_right, sm2]
  rfl

theorem comm_smul_right (c : QStar) (X Y : Op b) (u w : LV b) : comm X (opSmul c Y) u w = c * comm X Y u w := by
  show opMul X (opSmul c Y) u w + -opMul (opSmul c Y) X u w = _
  rw [opMul_smul_left, opMul_smul_right, sm2]
  rfl

/-- Triple products in right-normal form. -/
def tri (X Y Z : Op b) (u w : LV b) : QStar := opMul X (opMul Y Z) u w

theorem comm_eq_opSub (X Y : Op b) : comm X Y = opSub (opMul X Y) (opMul Y X) := rfl

/-- `[X, [Y, Z]] = XYZ − XZY − YZX + ZYX` (from associativity). -/
theorem comm_comm_eq (X Y Z : Op b) (u w : LV b) :
    comm X (comm Y Z) u w = (tri X Y Z u w + -tri X Z Y u w) + -(tri Y Z X u w + -tri Z Y X u w) := by
  show opMul X (comm Y Z) u w + -opMul (comm Y Z) X u w = _
  rw [comm_eq_opSub, opMul_sub_right, opMul_sub_left, opMul_assoc Y Z X, opMul_assoc Z Y X]
  rfl

def j1 : PE := vv i0
def j2 : PE := vv i1
def j3 : PE := vv i2
def j4 : PE := vv i3
def j5 : PE := vv i4
def j6 : PE := vv i5

/-- Variables: `XYZ, XZY, YZX, ZYX, YXZ, ZXY`. -/
theorem c_jac6 : polyCheck (((j1 + -j2) + -(j3 + -j4)) + ((j3 + -j5) + -(j6 + -j2)) + ((j6 + -j4) + -(j1 + -j5)))
    PE.zero = true := by decide +kernel

/-- **Jacobi identity** for the local operator commutator, every arity. -/
theorem comm_jacobi (X Y Z : Op b) (u w : LV b) :
    comm X (comm Y Z) u w + comm Y (comm Z X) u w + comm Z (comm X Y) u w = 𝟘 := by
  rw [comm_comm_eq, comm_comm_eq, comm_comm_eq]
  exact polyCheck_sound (lookup [tri X Y Z u w, tri X Z Y u w, tri Y Z X u w, tri Z Y X u w, tri Y X Z u w,
    tri Z X Y u w]) c_jac6

/-- A symmetric and skew operator vanishes. -/
theorem symm_skew_zero {X : Op b} (h1 : IsSymm X) (h2 : IsSkew X) : IsZeroOp X := fun u w => by
  have e := h2 u w
  rw [h1 u w] at e
  rw [h1 u w]
  exact eq_zero_of_eq_neg e

/-! ### Generated Lie algebras versus spans -/

/-- The Lie subalgebra generated by a family `S`. -/
inductive LieGen (S : Op b → Prop) : Op b → Prop
  | base {X : Op b} : S X → LieGen S X
  | zero : LieGen S opZero
  | add {X Y : Op b} : LieGen S X → LieGen S Y → LieGen S (opAdd X Y)
  | smul (c : QStar) {X : Op b} : LieGen S X → LieGen S (opSmul c X)
  | br {X Y : Op b} : LieGen S X → LieGen S Y → LieGen S (comm X Y)

/-- The linear span of a family. -/
inductive LinSpan (S : Op b → Prop) : Op b → Prop
  | base {X : Op b} : S X → LinSpan S X
  | zero : LinSpan S opZero
  | add {X Y : Op b} : LinSpan S X → LinSpan S Y → LinSpan S (opAdd X Y)
  | smul (c : QStar) {X : Op b} : LinSpan S X → LinSpan S (opSmul c X)

/-- The linear span of the first commutators `[X, Y]`, `X, Y ∈ S`. -/
inductive FirstComm (S : Op b → Prop) : Op b → Prop
  | base {X Y : Op b} : S X → S Y → FirstComm S (comm X Y)
  | zero : FirstComm S opZero
  | add {X Y : Op b} : FirstComm S X → FirstComm S Y → FirstComm S (opAdd X Y)
  | smul (c : QStar) {X : Op b} : FirstComm S X → FirstComm S (opSmul c X)

theorem lieGen_comm {S : Op b → Prop} {X Y : Op b} (hX : S X) (hY : S Y) : LieGen S (comm X Y) :=
  LieGen.br (LieGen.base hX) (LieGen.base hY)

theorem linSpan_sub_lieGen {S : Op b → Prop} {X : Op b} (h : LinSpan S X) : LieGen S X := by
  induction h with
  | base h => exact LieGen.base h
  | zero => exact LieGen.zero
  | add _ _ ih1 ih2 => exact LieGen.add ih1 ih2
  | smul c _ ih => exact LieGen.smul c ih

theorem firstComm_sub_lieGen {S : Op b → Prop} {X : Op b} (h : FirstComm S X) : LieGen S X := by
  induction h with
  | base h1 h2 => exact lieGen_comm h1 h2
  | zero => exact LieGen.zero
  | add _ _ ih1 ih2 => exact LieGen.add ih1 ih2
  | smul c _ ih => exact LieGen.smul c ih

/-- The span of a symmetric family is symmetric. -/
theorem linSpan_symm {S : Op b → Prop} (hS : ∀ X, S X → IsSymm X) {X : Op b} (h : LinSpan S X) : IsSymm X := by
  induction h with
  | base h => exact hS _ h
  | zero => exact fun _ _ => rfl
  | add _ _ ih1 ih2 =>
    intro u w
    show _ + _ = _ + _
    rw [ih1 u w, ih2 u w]
  | smul c _ ih =>
    intro u w
    show c * _ = c * _
    rw [ih u w]

/-- First commutators of a symmetric family are skew. -/
theorem firstComm_skew {S : Op b → Prop} (hS : ∀ X, S X → IsSymm X) {X : Op b} (h : FirstComm S X) :
    IsSkew X := by
  induction h with
  | base h1 h2 => exact comm_skew (hS _ h1) (hS _ h2)
  | zero => exact fun _ _ => neg_zero.symm
  | add _ _ ih1 ih2 =>
    intro u w
    show _ + _ = -(_ + _)
    rw [ih1 u w, ih2 u w, neg_add]
  | smul c _ ih =>
    intro u w
    show c * _ = -(c * _)
    rw [ih u w, mul_neg]

/-- The symmetric response family: all `respR A` and `respP A`. -/
def RespFam (X : Op b) : Prop := ∃ A : Child b → Bool, X = respR A ∨ X = respP A

theorem respFam_symm (X : Op b) (h : RespFam X) : IsSymm X := by
  obtain ⟨A, hA | hA⟩ := h
  · rw [hA]
    exact respR_symm A
  · rw [hA]
    exact respP_symm A

/-- **The response family is not bracket closed**: for nonempty `A ≠ B`, `[R_A, R_B]` lies in the
generated Lie algebra but not in the span of the responses. -/
theorem resp_span_not_closed {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true)
    (hne : A ≠ B) :
    LieGen RespFam (comm (respR A) (respR B)) ∧ ¬ LinSpan RespFam (comm (respR A) (respR B)) := by
  refine ⟨lieGen_comm ⟨A, Or.inl rfl⟩ ⟨B, Or.inl rfl⟩, fun h => ?_⟩
  obtain ⟨u, w, hne'⟩ := commRR_nonzero hA hB hne
  exact hne' (symm_skew_zero (linSpan_symm respFam_symm h) (comm_respR_respR_skew A B) u w)

end OpLie

/-! ## The two-star union carrier -/

section ULie
variable {b : TreeN}

/-- **Associativity** of `umul` on the two-star carrier. -/
theorem umul_assoc (X Y Z : UOp b) : umul (umul X Y) Z = umul X (umul Y Z) := by
  funext u w
  unfold umul
  rw [sumU_congr (fun x => (sumU_mul_right (Z x w) (fun y => X u y * Y y x)).symm), sumU_swap]
  refine sumU_congr (fun y => ?_)
  rw [← sumU_mul_left]
  exact sumU_congr (fun x => mul_assoc _ _ _)

theorem umul_sub_left (X Y Z : UOp b) (u w : UV b) : umul (uSub X Y) Z u w = umul X Z u w + -umul Y Z u w := by
  show sumU b (fun x => (X u x + -Y u x) * Z x w) = sumU b (fun x => X u x * Z x w) + -sumU b (fun x => Y u x * Z x w)
  rw [← sumU_sub]
  exact sumU_congr fun x => by rw [right_distrib, neg_mul]

theorem umul_sub_right (X Y Z : UOp b) (u w : UV b) : umul Z (uSub X Y) u w = umul Z X u w + -umul Z Y u w := by
  show sumU b (fun x => Z u x * (X x w + -Y x w)) = sumU b (fun x => Z u x * X x w) + -sumU b (fun x => Z u x * Y x w)
  rw [← sumU_sub]
  exact sumU_congr fun x => by rw [left_distrib, mul_neg]

def utri (X Y Z : UOp b) (u w : UV b) : QStar := umul X (umul Y Z) u w

theorem ucomm_comm_eq (X Y Z : UOp b) (u w : UV b) :
    ucomm X (ucomm Y Z) u w = (utri X Y Z u w + -utri X Z Y u w) + -(utri Y Z X u w + -utri Z Y X u w) := by
  show umul X (uSub (umul Y Z) (umul Z Y)) u w + -umul (uSub (umul Y Z) (umul Z Y)) X u w = _
  rw [umul_sub_right, umul_sub_left, umul_assoc Y Z X, umul_assoc Z Y X]
  rfl

/-- **Jacobi identity** on the two-star carrier. -/
theorem ucomm_jacobi (X Y Z : UOp b) (u w : UV b) :
    ucomm X (ucomm Y Z) u w + ucomm Y (ucomm Z X) u w + ucomm Z (ucomm X Y) u w = 𝟘 := by
  rw [ucomm_comm_eq, ucomm_comm_eq, ucomm_comm_eq]
  exact polyCheck_sound (lookup [utri X Y Z u w, utri X Z Y u w, utri Y Z X u w, utri Z Y X u w, utri Y X Z u w,
    utri Z X Y u w]) c_jac6

end ULie

/-! ## Controls -/

/-- `b = 0`: the one-vertex carrier is commutative. -/
theorem comm_zero_arity (X Y : Op TreeN.zero) (u w : LV TreeN.zero) : comm X Y u w = 𝟘 := by
  cases u with
  | leaf i => exact (Child.zero_empty i).elim
  | center =>
    cases w with
    | leaf i => exact (Child.zero_empty i).elim
    | center =>
      show (X LV.center LV.center * Y LV.center LV.center + 𝟘) +
        -(Y LV.center LV.center * X LV.center LV.center + 𝟘) = 𝟘
      rw [mul_comm, add_neg_cancel]

/-- The singleton and the pair as Boolean selections. -/
def selOne {b : TreeN} (c : Child b) : Child b → Bool := fun i => if i = c then true else false
def selTwo {b : TreeN} (c d : Child b) : Child b → Bool := fun i => if i = c then true else if i = d then true else false

theorem resp_controls {b : TreeN} {c d : Child b} (hcd : c ≠ d) :
    (∃ u w, comm (respR (selOne c)) (respR (selTwo c d)) u w ≠ 𝟘) ∧
    IsZeroOp (comm (respP (selOne c)) (respP (selTwo c d))) := by
  have hsub : ∀ l, selOne c l = true → selTwo c d l = true := fun l h => by
    unfold selOne at h
    unfold selTwo
    by_cases e : l = c
    · rw [ite_eq_left e]
    · rw [ite_eq_right e] at h
      exact absurd h (by decide)
  refine ⟨nested_respR_noncommute ⟨c, ite_eq_left rfl⟩ hsub (fun e => ?_), nested_respP_commute hsub⟩
  have h1 := congrFun e d
  unfold selOne selTwo at h1
  rw [ite_eq_right (fun h => hcd h.symm), ite_eq_right (fun h => hcd h.symm), ite_eq_left rfl] at h1
  exact absurd h1 (by decide)

/-- `b = 2` control. -/
theorem resp_controls_two :
    (∃ u w, comm (respR (selOne (Child.first (TreeN.zero_lt_succ TreeN.one) : Child TreeN.two)))
      (respR (selTwo (Child.first (TreeN.zero_lt_succ TreeN.one)) (Child.second (TreeN.lt_succ_self TreeN.one))))
      u w ≠ 𝟘) ∧
    IsZeroOp (comm (respP (selOne (Child.first (TreeN.zero_lt_succ TreeN.one) : Child TreeN.two)))
      (respP (selTwo (Child.first (TreeN.zero_lt_succ TreeN.one)) (Child.second (TreeN.lt_succ_self TreeN.one))))) :=
  resp_controls (Child.first_ne_second _ _)

/-- `b = 4` control. -/
theorem resp_controls_four :
    (∃ u w, comm (respR (selOne q1)) (respR (selTwo q1 q2)) u w ≠ 𝟘) ∧
    IsZeroOp (comm (respP (selOne q1)) (respP (selTwo q1 q2))) :=
  resp_controls (by decide)

end LocalStar

end
