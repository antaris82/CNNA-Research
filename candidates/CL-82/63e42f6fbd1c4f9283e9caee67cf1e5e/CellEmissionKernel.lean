import Phase3_0178.GenesisCellObservability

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
