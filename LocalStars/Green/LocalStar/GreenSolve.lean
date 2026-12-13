module

public import LocalStar.Grounded

@[expose] public section

/-!
# Task 05 — A. A minimal finite solve interface on an addressed terminal carrier

Everything here is finite linear algebra over `QStar` on the carrier `B.list` of a terminal
enumeration `B : Terminals b` (duplicate-free, nonempty list of global word addresses).  Matrices
are the Task 03 representation `WOp b = Word (Child b) → Word (Child b) → QStar`; only their
entries at listed addresses are used.

* `mv B M u x = Σ_{z ∈ B} M x z * u z` — the matrix–vector product on the carrier;
* `SymmOn`, `PosDefOn` (strict positive definiteness of `QB B M`), `IsRightInv`;
* `eq_of_mv_eq` — **uniqueness**: a strictly positive definite matrix is injective on the carrier;
* `rinv_symm`, `rinv_left`, `rinv_pos_def` — a right inverse of a symmetric strictly positive
  definite matrix is symmetric, is also a left inverse, and is strictly positive definite;
* `mv_rinv` — **existence**: `u = G j` solves `M u = j` on the carrier.

No matrix package, no alternate scalar carrier and no inverse axiom: the right inverse is an
explicit hypothesis here, and it is *constructed* for the grounded responses in `GreenCore`.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)

namespace LocalStar

namespace Green

open FTree Ground

variable {b : TreeN}

/-- Matrix–vector product on the terminal carrier. -/
def mv (B : Terminals b) (M : WOp b) (u : Word (Child b) → QStar) (x : Word (Child b)) : QStar :=
  sumL B.list (fun z => M x z * u z)

/-- Symmetry on the carrier. -/
def SymmOn (B : Terminals b) (M : WOp b) : Prop :=
  ∀ x y, InL x B.list → InL y B.list → M x y = M y x

/-- Strict positive definiteness of the carrier quadratic form. -/
def PosDefOn (B : Terminals b) (M : WOp b) : Prop :=
  ∀ (f : Word (Child b) → QStar) (x : Word (Child b)), InL x B.list → f x ≠ 𝟘 → 𝟘 < QB B M f

/-- `G` is a right inverse of `M` on the carrier: `Σ_{z∈B} M x z G z y = δ_{xy}` for `x, y ∈ B`. -/
def IsRightInv (B : Terminals b) (M G : WOp b) : Prop :=
  ∀ x y, InL x B.list → InL y B.list → mv B M (fun z => G z y) x = pt y x

theorem QB_eq_mv (B : Terminals b) (M : WOp b) (f : Word (Child b) → QStar) :
    QB B M f = sumL B.list (fun x => f x * mv B M f x) := rfl

theorem mv_congr (B : Terminals b) (M : WOp b) {u u' : Word (Child b) → QStar}
    (h : ∀ z, InL z B.list → u z = u' z) (x : Word (Child b)) : mv B M u x = mv B M u' x :=
  sumL_congr fun z hz => by rw [h z hz]

theorem mv_sub (B : Terminals b) (M : WOp b) (u u' : Word (Child b) → QStar) (x : Word (Child b)) :
    mv B M (fun z => u z + -u' z) x = mv B M u x + -mv B M u' x := by
  unfold mv
  rw [sumL_congr (g := fun z => M x z * u z + -(M x z * u' z)) (fun z _ => by
    rw [left_distrib, mul_neg]), sumL_add, sumL_neg]

/-- On a finite list a function either has a nonzero value at a listed point or vanishes on it
(decided by the decidable order of `QStar`). -/
theorem exists_ne_or_zero {α : Type} (f : α → QStar) :
    (l : List α) → (∃ x, InL x l ∧ f x ≠ 𝟘) ∨ (∀ x, InL x l → f x = 𝟘)
  | [] => Or.inr (fun _ h => nomatch h)
  | a :: l =>
    match decEqK (f a) 𝟘 with
    | isFalse ne => Or.inl ⟨a, Or.inl rfl, ne⟩
    | isTrue e =>
      match exists_ne_or_zero f l with
      | Or.inl ⟨x, hx, hne⟩ => Or.inl ⟨x, Or.inr hx, hne⟩
      | Or.inr h => Or.inr (fun x hx => match hx with
        | Or.inl e' => by rw [e']; exact e
        | Or.inr hx' => h x hx')

/-- **Uniqueness** on the carrier: a strictly positive definite matrix is injective. -/
theorem eq_of_mv_eq {B : Terminals b} {M : WOp b} (hM : PosDefOn B M) {u u' : Word (Child b) → QStar}
    (h : ∀ x, InL x B.list → mv B M u x = mv B M u' x) : ∀ x, InL x B.list → u x = u' x := by
  intro x hx
  have hd : ∀ z, InL z B.list → mv B M (fun w => u w + -u' w) z = 𝟘 := fun z hz => by
    rw [mv_sub, h z hz, add_neg_cancel]
  have hQ : QB B M (fun w => u w + -u' w) = 𝟘 := by
    rw [QB_eq_mv]
    exact sumL_eq_zero fun z hz => by rw [hd z hz, mul_zero]
  match decEqK (u x + -u' x) 𝟘 with
  | isTrue e => exact (sub_eq_zero_iff _ _).mp e
  | isFalse ne =>
    have hp := hM (fun w => u w + -u' w) x hx ne
    rw [hQ] at hp
    exact absurd hp (lt_irrefl _)

/-- Self-adjointness of a symmetric matrix for the carrier pairing. -/
theorem sumL_mv_swap {B : Terminals b} {M : WOp b} (hM : SymmOn B M) (u v : Word (Child b) → QStar) :
    sumL B.list (fun z => mv B M u z * v z) = sumL B.list (fun w => u w * mv B M v w) := by
  unfold mv
  rw [sumL_congr (g := fun z => sumL B.list (fun w => M z w * u w * v z)) (fun z _ =>
    (sumL_mul_right B.list (v z) (fun w => M z w * u w)).symm), sumL_swap]
  refine sumL_congr fun w hw => ?_
  rw [← sumL_mul_left]
  refine sumL_congr fun z hz => ?_
  rw [hM z w hz hw, mul_comm (M w z) (u w), mul_assoc]

/-- A right inverse of a symmetric matrix is symmetric. -/
theorem rinv_symm {B : Terminals b} {M G : WOp b} (hM : SymmOn B M) (hG : IsRightInv B M G) :
    SymmOn B G := by
  intro x y hx hy
  have e1 : G x y = sumL B.list (fun z => mv B M (fun w => G w x) z * G z y) := by
    rw [← sumL_pt_mem B.nodup hx (fun z => G z y)]
    exact sumL_congr fun z hz => by rw [hG z x hz hx]
  rw [e1, sumL_mv_swap hM, sumL_congr (g := fun w => G w x * pt y w) (fun w hw => by
    rw [hG w y hw hy]), sumL_mul_pt B.nodup hy]

/-- A right inverse of a symmetric matrix is also a left inverse. -/
theorem rinv_left {B : Terminals b} {M G : WOp b} (hM : SymmOn B M) (hG : IsRightInv B M G) :
    ∀ x y, InL x B.list → InL y B.list → sumL B.list (fun z => G x z * M z y) = pt y x := by
  intro x y hx hy
  have hGs := rinv_symm hM hG
  rw [sumL_congr (g := fun z => M y z * G z x) (fun z hz => by
    rw [hGs x z hx hz, hM z y hz hy, mul_comm]), pt_comm]
  exact hG y x hy hx

/-- **Existence**: `G j` solves `M u = j` on the carrier. -/
theorem mv_rinv {B : Terminals b} {M G : WOp b} (hG : IsRightInv B M G) (j : Word (Child b) → QStar) :
    ∀ x, InL x B.list → mv B M (mv B G j) x = j x := by
  intro x hx
  unfold mv
  rw [sumL_congr (g := fun z => sumL B.list (fun y => M x z * G z y * j y)) (fun z _ => by
    rw [← sumL_mul_left]
    exact sumL_congr fun y _ => (mul_assoc _ _ _).symm), sumL_swap]
  rw [sumL_congr (g := fun y => pt y x * j y) (fun y hy =>
    (sumL_mul_right B.list (j y) (fun z => M x z * G z y)).trans (congrArg (· * j y) (hG x y hx hy))),
    sumL_congr (g := fun y => pt x y * j y) (fun y _ => by rw [pt_comm]), sumL_pt_mem B.nodup hx]

/-- **Strict positive definiteness of a right inverse** of a symmetric strictly positive definite
matrix: `QB B G q = QB B M (G q)` and `G q` does not vanish on the carrier if `q` does not. -/
theorem rinv_pos_def {B : Terminals b} {M G : WOp b} (hM : SymmOn B M) (hP : PosDefOn B M)
    (hG : IsRightInv B M G) : PosDefOn B G := by
  intro q x hx hne
  have hu := mv_rinv hG q
  have eQ : QB B G q = QB B M (mv B G q) := by
    rw [QB_eq_mv, QB_eq_mv]
    rw [sumL_congr (g := fun z => mv B M (mv B G q) z * mv B G q z) (fun z hz => by
      show q z * mv B G q z = mv B M (mv B G q) z * mv B G q z
      rw [hu z hz])]
    rw [sumL_mv_swap hM]
  rw [eQ]
  match exists_ne_or_zero (mv B G q) B.list with
  | Or.inl ⟨z, hz, hz0⟩ => exact hP _ z hz hz0
  | Or.inr h0 =>
    refine absurd ?_ hne
    rw [← hu x hx]
    exact sumL_eq_zero fun z hz => by
      show M x z * mv B G q z = 𝟘
      rw [h0 z hz, mul_zero]

/-- Diagonal entries of a strictly positive definite matrix are strictly positive. -/
theorem diag_pos_of_pos_def {B : Terminals b} {M : WOp b} (hP : PosDefOn B M) {v : Word (Child b)}
    (hv : InL v B.list) : 𝟘 < M v v := by
  rw [← QB_pt B M hv]
  refine hP _ v hv ?_
  rw [pt_self]
  exact one_ne_zero'

/-- Two right inverses of a strictly positive definite matrix agree on the carrier. -/
theorem rinv_unique {B : Terminals b} {M G G' : WOp b} (hP : PosDefOn B M) (hG : IsRightInv B M G)
    (hG' : IsRightInv B M G') : ∀ x y, InL x B.list → InL y B.list → G x y = G' x y := by
  intro x y hx hy
  exact eq_of_mv_eq hP (u := fun z => G z y) (u' := fun z => G' z y)
    (fun z hz => by rw [hG z y hz hy, hG' z y hz hy]) x hx

end Green

end LocalStar
end
