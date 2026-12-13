module

public import LocalStar.Operators

@[expose] public section

/-!
# Generic finite operator-history algebra (narrow interface)

Task 13 import repair: the generic part of `LocalStar.LocalHistory` (Task 11), moved without any
change of name, namespace, statement or proof.  It depends only on the labelled operator carrier
`Op b` (`LocalStar.Operators`: `opMul`, `comm`, `opSub`, `opMul_sub_left/right`) and on the
intrinsic count `countL` (`LocalStar.Algebra`).  It does **not** depend on any local-star
response family, classification, Green, completion or test module.

* commutator difference identities: `comm_sub_left`, `comm_sub_right`, `comm_triangle`,
  `comm_congr'`;
* the historical observables of an arbitrary response map `resp : α → Op b` on a stage list
  `x :: l` (latest first): `cseq`, `sigmaC`, `oldest`, `OpListEq`;
* generic laws: `countL_cseq`, `sigmaC_stutter`, `sigmaC_append`, `oldest_append`,
  `sigmaC_insert_repeat`, `cseq_insert_repeat_ne`, `sigmaC_refine`, `sigmaC_refine_at`,
  `sigmaC_exchange`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! ## Generic operator algebra on the labelled carrier -/

theorem sub4 (p q r s : QStar) : p + -q + -(r + -s) = p + -r + -(q + -s) := by
  rw [sub_sub', sub_sub', add_left_comm q r (-s)]

/-- `[X − Y, Z] = [X, Z] − [Y, Z]`. -/
theorem comm_sub_left (X Y Z : Op b) (u w : LV b) :
    comm (opSub X Y) Z u w = comm X Z u w + -comm Y Z u w := by
  show opMul (opSub X Y) Z u w + -opMul Z (opSub X Y) u w =
    (opMul X Z u w + -opMul Z X u w) + -(opMul Y Z u w + -opMul Z Y u w)
  rw [opMul_sub_left, opMul_sub_right]
  exact sub4 _ _ _ _

/-- `[Z, X − Y] = [Z, X] − [Z, Y]`. -/
theorem comm_sub_right (X Y Z : Op b) (u w : LV b) :
    comm Z (opSub X Y) u w = comm Z X u w + -comm Z Y u w := by
  show opMul Z (opSub X Y) u w + -opMul (opSub X Y) Z u w =
    (opMul Z X u w + -opMul X Z u w) + -(opMul Z Y u w + -opMul Y Z u w)
  rw [opMul_sub_left, opMul_sub_right]
  exact sub4 _ _ _ _

theorem tri_aux (p q s : QStar) : p + -q + -(𝟘 + -s) = p + s + -q := by
  rw [zero_add, neg_neg, add_right_comm]

/-- **Triangle identity** `[z − m, m − y] = [z, m] + [m, y] − [z, y]`. -/
theorem comm_triangle (z m y : Op b) (u w : LV b) :
    comm (opSub z m) (opSub m y) u w = comm z m u w + comm m y u w + -comm z y u w := by
  rw [comm_sub_left, comm_sub_right, comm_sub_right, comm_self m u w]
  exact tri_aux _ _ _

theorem comm_congr' {X X' Y Y' : Op b} (hX : ∀ u w, X u w = X' u w) (hY : ∀ u w, Y u w = Y' u w)
    (u w : LV b) : comm X Y u w = comm X' Y' u w := by
  have e1 : X = X' := funext fun u => funext fun w => hX u w
  have e2 : Y = Y' := funext fun u => funext fun w => hY u w
  rw [e1, e2]

/-! ## Historical observables (generic in the response map) -/

/-- Ordered consecutive commutators `[K_{i+1}, K_i]` of a stage list `x :: l` (latest first). -/
def cseq {α : Type} (resp : α → Op b) : α → List α → List (Op b)
  | _, [] => []
  | x, y :: l => comm (resp x) (resp y) :: cseq resp y l

/-- The aggregate historical observable `Σ_C = Σ_i [K_{i+1}, K_i]` (entrywise finite sum on the
common carrier `LV b`). -/
def sigmaC {α : Type} (resp : α → Op b) : α → List α → Op b
  | _, [] => fun _ _ => 𝟘
  | x, y :: l => fun u w => comm (resp x) (resp y) u w + sigmaC resp y l u w

/-- The oldest stage of `x :: l`. -/
def oldest {α : Type} : α → List α → α
  | x, [] => x
  | _, y :: l => oldest y l

/-- Entrywise equality of two finite operator sequences (same number of terms). -/
def OpListEq : List (Op b) → List (Op b) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | X :: l, Y :: m => (∀ u w, X u w = Y u w) ∧ OpListEq l m

theorem countL_cseq {α : Type} (resp : α → Op b) : (x : α) → (l : List α) →
    countL (cseq resp x l) = countL l
  | _, [] => rfl
  | _, y :: l => congrArg TreeN.succ (countL_cseq resp y l)

/-- **Stuttering invariance of `Σ_C`**: repeating the latest stage does not change `Σ_C`. -/
theorem sigmaC_stutter {α : Type} (resp : α → Op b) (x : α) (l : List α) (u w : LV b) :
    sigmaC resp x (x :: l) u w = sigmaC resp x l u w := by
  show comm (resp x) (resp x) u w + sigmaC resp x l u w = _
  rw [comm_self (resp x) u w, zero_add]

/-- `Σ_C` is additive under concatenation of histories. -/
theorem sigmaC_append {α : Type} (resp : α → Op b) : (x : α) → (p q : List α) → (u w : LV b) →
    sigmaC resp x (appL p q) u w = sigmaC resp x p u w + sigmaC resp (oldest x p) q u w
  | _, [], _, _, _ => (zero_add _).symm
  | x, y :: p, q, u, w => by
    show comm (resp x) (resp y) u w + sigmaC resp y (appL p q) u w =
      comm (resp x) (resp y) u w + sigmaC resp y p u w + sigmaC resp (oldest y p) q u w
    rw [sigmaC_append resp y p q u w, add_assoc]

theorem oldest_append {α : Type} : (x : α) → (p q : List α) →
    oldest x (appL p q) = oldest (oldest x p) q
  | _, [], _ => rfl
  | _, y :: p, q => oldest_append y p q

/-- **Insertion of an unchanged intermediate configuration** anywhere in the history leaves
`Σ_C` unchanged. -/
theorem sigmaC_insert_repeat {α : Type} (resp : α → Op b) (x : α) (p : List α) (y : α)
    (q : List α) (u w : LV b) :
    sigmaC resp x (appL p (y :: y :: q)) u w = sigmaC resp x (appL p (y :: q)) u w := by
  rw [sigmaC_append, sigmaC_append]
  refine congrArg (HAdd.hAdd _) ?_
  show comm (resp (oldest x p)) (resp y) u w + sigmaC resp y (y :: q) u w =
    comm (resp (oldest x p)) (resp y) u w + sigmaC resp y q u w
  rw [sigmaC_stutter]

theorem succ_ne_self' : (n : TreeN) → TreeN.succ n ≠ n := fun n e => by
  have h := TreeN.lt_succ_self n
  rw [e] at h
  exact TreeN.lt_irrefl n h

/-- **The ordered commutator sequence is not stutter-invariant**: inserting a repeated stage
adds a (zero) term, so the sequences differ. -/
theorem cseq_insert_repeat_ne {α : Type} (resp : α → Op b) (x : α) (l : List α) :
    cseq resp x (x :: l) ≠ cseq resp x l := fun e => by
  have h := congrArg countL e
  rw [countL_cseq, countL_cseq] at h
  exact succ_ne_self' _ h

theorem refine_aux (a c d s : QStar) : a + (c + s) = d + s + (a + c + -d) := by
  rw [add_comm (a + c) (-d), add_comm d s, add_assoc s d, ← add_assoc d (-d), add_neg_cancel,
    zero_add, add_comm s, add_assoc]

/-- **Refinement formula** (generic): splitting the latest step `y → x` through an intermediate
stage `m` changes `Σ_C` by exactly `[x − m, m − y]`. -/
theorem sigmaC_refine {α : Type} (resp : α → Op b) (x m y : α) (l : List α) (u w : LV b) :
    sigmaC resp x (m :: y :: l) u w =
      sigmaC resp x (y :: l) u w + comm (opSub (resp x) (resp m)) (opSub (resp m) (resp y)) u w := by
  show comm (resp x) (resp m) u w + (comm (resp m) (resp y) u w + sigmaC resp y l u w) =
    comm (resp x) (resp y) u w + sigmaC resp y l u w + _
  rw [comm_triangle]
  exact refine_aux _ _ _ _

/-- Refinement at an arbitrary position of the history. -/
theorem sigmaC_refine_at {α : Type} (resp : α → Op b) (x : α) (p : List α) (m y : α) (l : List α)
    (u w : LV b) :
    sigmaC resp x (appL p (m :: y :: l)) u w =
      sigmaC resp x (appL p (y :: l)) u w +
        comm (opSub (resp (oldest x p)) (resp m)) (opSub (resp m) (resp y)) u w := by
  rw [sigmaC_append, sigmaC_append, sigmaC_refine, add_assoc]

/-- **Exchange formula** (generic): two two-step paths `y → m₁ → x` and `y → m₂ → x` with the
same endpoints differ in `Σ_C` by the difference of their triangle terms. -/
theorem sigmaC_exchange {α : Type} (resp : α → Op b) (x m₁ m₂ y : α) (l : List α) (u w : LV b) :
    sigmaC resp x (m₁ :: y :: l) u w + comm (opSub (resp x) (resp m₂)) (opSub (resp m₂) (resp y)) u w =
      sigmaC resp x (m₂ :: y :: l) u w +
        comm (opSub (resp x) (resp m₁)) (opSub (resp m₁) (resp y)) u w := by
  rw [sigmaC_refine, sigmaC_refine, add_right_comm]

end LocalStar
end
