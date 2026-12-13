import Phase3_0105.Memory
import Phase3_0148.ResponseComplementNet
import Rootless_Global.G564HaarReversibleResponseStep
import LocalStar.PolyIdentity

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => omegaHaarCompletion_reflection
local notation "U" => omegaHaarCompletion_responseStep
local notation "Q" => omegaHaarCompletion_residual

theorem ff_cell_nested_complement_idem (p : N) (a d : OmegaHaarAnchorIndex)
    (hd : OmegaHaarAnchorLE d a) (x : H p) :
    p3netDelta p a d (p3netDelta p a d x) = p3netDelta p a d x := by
  unfold p3netDelta
  rw [omegaHaarCompletion_reminimize_difference p a,
    omegaHaarCompletion_reminimize_difference p d,
    omegaHaarCompletion_reminimize_idem p a,
    omegaHaarCompletion_reminimize_nested_up p d a hd,
    omegaHaarCompletion_reminimize_nested_down p d a hd,
    omegaHaarCompletion_reminimize_idem p d]
  rw [show D p (P p d x) (P p d x) = Z p from
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
    p3gp_difference_zero_right]

private def ffCellV0 : PE := PE.var TreeN.zero
private def ffCellV1 : PE := PE.var TreeN.one
private def ffCellV2 : PE := PE.var (TreeN.succ TreeN.one)

private theorem ffCellWordCert : polyCheck
    (((PE.one+PE.one)*(PE.one+PE.one))*ffCellV0 +
      (-((PE.one+PE.one)*ffCellV1) + (-((PE.one+PE.one)*ffCellV0)+ffCellV2)))
    (ffCellV2 + -((PE.one+PE.one)*(ffCellV1 + -ffCellV0))) = true := by
  decide +kernel

theorem ff_cell_complement_word (p : N) (a d : OmegaHaarAnchorIndex)
    (hd : OmegaHaarAnchorLE d a) (x : H p) :
    U p a d x = D p x (S p omegaRealTwo (p3netDelta p a d x)) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_responseStep_pair_expand,
    omegaHaarCompletion_reminimize_nested_up p d a hd,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  unfold p3netDelta
  rw [omegaHaarCompletion_pair_difference_right]
  unfold omegaRealTwo
  exact polyCheck_sound (ρ := lookup [B p y (P p d x), B p y (P p a x), B p y x]) ffCellWordCert

private theorem ffCell_reflection_fixed (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) : R p a x = x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_reflection_right,hx,omegaRealTwo_mul_eq_add,
    add_assoc,add_neg_cancel,add_zero]

private def ffCellV3 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.one))

private theorem ffCellResidualCert : polyCheck
    ((ffCellV0 + -ffCellV1) + -(ffCellV2 + -ffCellV3))
    ((ffCellV0 + -ffCellV2) + -(ffCellV1 + -ffCellV3)) = true := by
  decide +kernel

private theorem ffCell_residual_difference (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    Q p a (D p x y) = D p (Q p a x) (Q p a y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (D p (D p x y) (P p a (D p x y))) =
    B p z (D p (D p x (P p a x)) (D p y (P p a y)))
  rw [omegaHaarCompletion_reminimize_difference]
  simp only [omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (ρ := lookup [B p z x,B p z y,B p z (P p a x),B p z (P p a y)]) ffCellResidualCert

private theorem ffCell_response_difference (p : N) (a d : OmegaHaarAnchorIndex) (x y : H p) :
    U p a d (D p x y) = D p (U p a d x) (U p a d y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [← omegaHaarCompletion_responseStep_reverseAdjoint p d a z (D p x y),
    omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_responseStep_reverseAdjoint p d a z x,
    omegaHaarCompletion_responseStep_reverseAdjoint p d a z y,
    omegaHaarCompletion_pair_difference_right]

private theorem ffCell_difference_residual (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    D p (P p a x) (Q p a x) = R p a x := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (D p (P p a x) (D p x (P p a x))) = B p z (R p a x)
  rw [omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_reflection_right,
    omegaRealTwo_mul_eq_add,neg_add,neg_neg,add_comm (-(B p z x)) (B p z (P p a x)),← add_assoc]

private theorem ffCell_sandwich (p : N) (a d : OmegaHaarAnchorIndex) (x : H p) :
    U p a d (R p a (U p a d x)) = R p a x := by
  change R p a (R p d (R p a (R p a (R p d x)))) = R p a x
  rw [omegaHaarCompletion_reflection_involution p a,
    omegaHaarCompletion_reflection_involution p d]

theorem ff_cell_cross_intertwine (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) :
    Q p a (U p a d (P p a (U p a d x))) =
      Q p a (U p a d (Q p a (U p a d x))) := by
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  rw [← ffCell_residual_difference p a,
    ← ffCell_response_difference p a d,ffCell_difference_residual p a,
    ffCell_sandwich p a d,ffCell_reflection_fixed p a x hx]
  change D p x (P p a x) = Z p
  rw [hx]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem ff_cell_dark_two_cycle (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (hy : P p a (U p a d x) = U p a d x) :
    U p a d (U p a d x) = x := by
  have hr : R p a (U p a d x) = U p a d x := ffCell_reflection_fixed p a _ hy
  have hq : R p d (U p a d x) = x := by
    calc
      R p d (U p a d x) = R p d (R p a (U p a d x)) := congrArg (R p d) hr.symm
      _ = x := omegaHaarCompletion_responseStep_inverse p a d x
  change R p a (R p d (U p a d x)) = x
  rw [hq]
  exact ffCell_reflection_fixed p a x hx

theorem ff_cell_dark_full_orbit (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (hy : P p a (U p a d x) = U p a d x) (n : TreeN) :
    P p a (cnnaMemory_iter p (U p a d) n x) = cnnaMemory_iter p (U p a d) n x ∧
    P p a (U p a d (cnnaMemory_iter p (U p a d) n x)) =
      U p a d (cnnaMemory_iter p (U p a d) n x) := by
  induction n with
  | nil => exact ⟨hx,hy⟩
  | cons u n ih =>
    cases u
    change P p a (U p a d (cnnaMemory_iter p (U p a d) n x)) =
      U p a d (cnnaMemory_iter p (U p a d) n x) ∧
      P p a (U p a d (U p a d (cnnaMemory_iter p (U p a d) n x))) =
        U p a d (U p a d (cnnaMemory_iter p (U p a d) n x))
    refine ⟨ih.2, ?_⟩
    rw [ff_cell_dark_two_cycle p a d _ ih.1 ih.2]
    exact ih.1

theorem ff_cell_dark_projected_orbit (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (hy : P p a (U p a d x) = U p a d x) (n : TreeN) :
    cnnaMemory_iter p (fun y => P p a (U p a d y)) n x =
      cnnaMemory_iter p (U p a d) n x := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change P p a (U p a d (cnnaMemory_iter p (fun y => P p a (U p a d y)) n x)) =
      U p a d (cnnaMemory_iter p (U p a d) n x)
    rw [ih]
    exact (ff_cell_dark_full_orbit p a d x hx hy n).2

theorem ff_cell_dark_no_fresh_emission (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (hy : P p a (U p a d x) = U p a d x) (n : TreeN) :
    omegaHaarCompletion_residual p a (U p a d
      (cnnaMemory_iter p (fun y => P p a (U p a d y)) n x)) = Z p := by
  rw [ff_cell_dark_projected_orbit p a d x hx hy n]
  change D p (U p a d (cnnaMemory_iter p (U p a d) n x))
    (P p a (U p a d (cnnaMemory_iter p (U p a d) n x))) = Z p
  rw [(ff_cell_dark_full_orbit p a d x hx hy n).2]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cell_nested_complement_idem
#print axioms LocalStar.Rootless.ff_cell_complement_word
#print axioms LocalStar.Rootless.ff_cell_cross_intertwine
#print axioms LocalStar.Rootless.ff_cell_dark_two_cycle
#print axioms LocalStar.Rootless.ff_cell_dark_full_orbit
#print axioms LocalStar.Rootless.ff_cell_dark_projected_orbit
#print axioms LocalStar.Rootless.ff_cell_dark_no_fresh_emission

-- CL-82 (claim 63e42f6fbd1c4f9283e9caee67cf1e5e): accepted candidate CellEmissionKernel.lean, body verbatim (import line omitted), appended after the existing #print axioms lines.

/-!
# CL-82 — stacked projected-cell emission kernel (P53)

For the fixed two-reflection response `U = U p a d` and the cell projection `P = P p a` with
residual `Q`, write `A y = P (U y)` (projected step), `C y = Q (U y)` (emission from the cell)
and `B y = Q (U y)` read on the residual side.  The existing cross-intertwining
`ff_cell_cross_intertwine` is exactly `C (A x) = B (C x)` for `x = P x`.  Iterating gives
`C (A^n x) = B^n (C x)`, and since `B` fixes the zero vector, every emission of the projected
orbit vanishes iff the first one does: the stacked emission map `(C, C A, …, C A^j)` has the same
kernel as `C` on the cell, for every nonempty stack.
-/

open CSR CRing TField TOField TreeR LocalStar.PolyId

namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => omegaHaarCompletion_responseStep
local notation "Q" => omegaHaarCompletion_residual

/-- The response step fixes the zero vector. -/
theorem ff_cell_response_zero (p : N) (a d : OmegaHaarAnchorIndex) : U p a d (Z p) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [← omegaHaarCompletion_responseStep_reverseAdjoint p d a z (Z p),
    omegaHaarCompletion_pair_zero_right, omegaHaarCompletion_pair_zero_right]

/-- The cell residual of the zero vector is zero. -/
theorem ff_cell_residual_zero (p : N) (a : OmegaHaarAnchorIndex) : Q p a (Z p) = Z p := by
  change D p (Z p) (P p a (Z p)) = Z p
  rw [omegaHaarCompletion_reminimize_zero]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

/-- The projected step keeps the cell: `P (A y) = A y`. -/
theorem ff_cell_projected_step_fixed (p : N) (a d : OmegaHaarAnchorIndex) (y : H p) :
    P p a (P p a (U p a d y)) = P p a (U p a d y) :=
  omegaHaarCompletion_reminimize_idem p a _

/-- **`CA = BC` on the cell** (packaging of `ff_cell_cross_intertwine`). -/
theorem ff_cell_emission_intertwine (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) :
    Q p a (U p a d (P p a (U p a d x))) = Q p a (U p a d (Q p a (U p a d x))) :=
  ff_cell_cross_intertwine p a d x hx

/-- The projected orbit stays in the cell. -/
theorem ff_cell_projected_iter_fixed (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (n : TreeN) :
    P p a (cnnaMemory_iter p (fun y => P p a (U p a d y)) n x) =
      cnnaMemory_iter p (fun y => P p a (U p a d y)) n x := by
  induction n with
  | nil => exact hx
  | cons u n _ =>
    cases u
    exact ff_cell_projected_step_fixed p a d _

/-- **Iterate law** `C (A^n x) = B^n (C x)` for `x = P x`. -/
theorem ff_cell_emission_iterate (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (n : TreeN) :
    Q p a (U p a d (cnnaMemory_iter p (fun y => P p a (U p a d y)) n x)) =
      cnnaMemory_iter p (fun y => Q p a (U p a d y)) n (Q p a (U p a d x)) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change Q p a (U p a d (P p a (U p a d (cnnaMemory_iter p (fun y => P p a (U p a d y)) n x)))) =
      Q p a (U p a d (cnnaMemory_iter p (fun y => Q p a (U p a d y)) n (Q p a (U p a d x))))
    rw [ff_cell_emission_intertwine p a d _ (ff_cell_projected_iter_fixed p a d x hx n), ih]

/-- The residual-side iterate fixes the zero vector. -/
theorem ff_cell_residual_iter_zero (p : N) (a d : OmegaHaarAnchorIndex) (n : TreeN) :
    cnnaMemory_iter p (fun y => Q p a (U p a d y)) n (Z p) = Z p := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change Q p a (U p a d (cnnaMemory_iter p (fun y => Q p a (U p a d y)) n (Z p))) = Z p
    rw [ih, ff_cell_response_zero, ff_cell_residual_zero]

/-- **Stacked kernel, unbounded form**: on the cell, all emissions of the projected orbit vanish
iff the first emission vanishes. -/
theorem ff_cell_emission_stack_kernel (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) :
    (∀ n : TreeN, Q p a (U p a d (cnnaMemory_iter p (fun y => P p a (U p a d y)) n x)) = Z p) ↔
      Q p a (U p a d x) = Z p := by
  constructor
  · intro h
    exact h TreeN.zero
  · intro h n
    rw [ff_cell_emission_iterate p a d x hx n, h]
    exact ff_cell_residual_iter_zero p a d n

/-- **Stacked kernel, every nonempty finite stack** `(C, C A, …, C A^j)`: its kernel on the cell
equals `ker C`. -/
theorem ff_cell_emission_stack_kernel_upto (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (j : TreeN) :
    (∀ n : TreeN, TreeN.PathLE n j →
        Q p a (U p a d (cnnaMemory_iter p (fun y => P p a (U p a d y)) n x)) = Z p) ↔
      Q p a (U p a d x) = Z p := by
  constructor
  · intro h
    exact h TreeN.zero (TreeN.zero_le j)
  · intro h n _
    exact (ff_cell_emission_stack_kernel p a d x hx).mpr h n

end LocalStar.Rootless
