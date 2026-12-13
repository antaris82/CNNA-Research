# CL-82 candidate (author: Claude) — stacked projected-cell emission kernel for P53

## Statement and scope

CL-82 (P53), claim `63e42f6fbd1c4f9283e9caee67cf1e5e`, base commit `6878fad6463679574609dd2083d34517aab411e1`, baseline `1f07bac1…fe9`. Author: Claude (owner authorisation 2026-12-13); independent kernel review and acceptance by ChatGPT.

Setting: the named Omega Haar energy completion `H p`, a fixed two-reflection response `U = U p a d`, the cell projection `P = P p a` and its residual `Q`. Write:
- `A y = P(U y)` for the projected step;
- `C y = Q(U y)` for the emission from the cell;
- `B y = Q(U y)` for the same map read on the residual side.

For `x = P x`:

- `ff_cell_emission_intertwine`: `C(A x) = B(C x)`. This is the native form of `CA = BC` and a packaging of the existing `ff_cell_cross_intertwine`.
- `ff_cell_emission_iterate`: `C(A^n x) = B^n(C x)` for every `n`, with iterates taken by `cnnaMemory_iter`.
- `ff_cell_emission_stack_kernel`: all emissions `C(A^n x)` vanish iff `C x = 0`.
- `ff_cell_emission_stack_kernel_upto`: for every `j`, the emissions `C(A^n x)` with `n ≤ j` vanish iff `C x = 0`. This is `ker(C, CA, …, CA^j) = ker C` on the cell for every nonempty stack.

Auxiliary public lemmas:
- `ff_cell_response_zero`: `U 0 = 0`;
- `ff_cell_residual_zero`: `Q 0 = 0`;
- `ff_cell_projected_step_fixed`: the projected step stays in the cell;
- `ff_cell_projected_iter_fixed`: the projected orbit stays in the cell;
- `ff_cell_residual_iter_zero`: `B^n 0 = 0`.

Scope:
- Fixed cell, fixed response and initial vector in the cell, as in P53.
- The observable is the stacked emission map, not every history or the full orbit.
- No changing cells, no exterior initial states, no arbitrary words, no Markov property.
- The statement is the kernel (zero-set) equality. The P53 phrase about "distinguishing linear directions" is its linear reading: the response, the projection and the residual are linear on the completion, so `ker` here is the kernel of a linear map. A rank formula in a compatible Hilbert realization is not asserted.

## Reuse and dependencies

Single import: `Phase3_0178.GenesisCellObservability`. Reused:
- `ff_cell_cross_intertwine` (the intertwining for `x = P x`);
- `cnnaMemory_iter` (the native iterate, from `Phase3_0105.Memory`);
- `omegaHaarCompletion_responseStep_reverseAdjoint` and `omegaHaarCompletion_pair_zero_right`, which give `U 0 = 0` via `omegaHaarCompletion_pair_ext`;
- `omegaHaarCompletion_reminimize_zero` and `omegaHaarCompletion_difference_zero_iff`, which give `Q 0 = 0`;
- `omegaHaarCompletion_reminimize_idem`;
- `TreeN.zero_le`.

No new carrier, operator or arithmetic. The residual-side map `B` is literally the same function as `C`; the distinction is only in the domain read (cell versus residual), as in P53.

## Derivation and countercheck

1. `C(A x) = Q U P U x` and `B(C x) = Q U Q U x`. The existing theorem `ff_cell_cross_intertwine` (proved from `U R_a U = R_a` and `R_a x = x`) equates them for `x = P x`.
2. Every projected iterate `A^n x` lies in the cell, because `P` is idempotent and `A^0 x = x = P x`. Induction with step 1 applied at `A^n x` gives `C(A^{n+1} x) = B(C(A^n x)) = B(B^n(C x))`.
3. `U 0 = 0`, since `⟨z, U 0⟩ = ⟨U' z, 0⟩ = 0` for all `z`. Also `Q 0 = 0 − P 0 = 0`. Hence `B^n 0 = 0`.
4. If `C x = 0`, every `C(A^n x) = B^n 0 = 0`. Conversely the stack at `n = 0` contains `C x` itself. The bounded form uses `0 ≤ j`.

Countercheck:
- In the classical picture this is the standard fact that an intertwining `CA = BC` makes `ker C` invariant under `A` and `ker(CA^k) ⊇ ker C`. The stacked observability matrix of a pair with this intertwining therefore saturates at the first block.
- Edge case `n = 0`: the statement reduces to the hypothesis.
- Nothing here needs `U x` to stay in the cell; that stronger hypothesis is used only by the existing `ff_cell_dark_*` theorems.

## Primary sources

None needed: the intertwining-invariance argument is elementary linear algebra (observability of an intertwined pair). No novelty claim; P53 itself cites none for this step.

## Implementation and build evidence

`CellEmissionKernel.lean` contains nine public theorems in `LocalStar.Rootless`. No name clashes in registered sources.

Host worktree (Lean 4.35.0 eb6cafb; tree 4bdfb9b, whose Lean sources and lakefile are identical to claim base 6878fad apart from `candidates/`):
- `lake build +Phase3_0178.GenesisCellObservability`: 958 jobs, exit 0.
- `lake env lean CellEmissionKernel.lean`: exit 0, no warnings.
- `#print axioms`: all nine `[propext, Quot.sound]`.
- No `Classical.choice`, `sorryAx`, `native_decide` or new axioms.

Raw evidence: `build.log`, `axioms.log`.

## Result and remaining obligations

The native packaging requested by CL-82 is proved: `CA = BC`, the iterate law, and the stacked kernel equality for every nonempty stack. A rank formula in a compatible Hilbert realization is not part of this candidate. If P53's paper text should keep the rank wording, it remains an analytic gloss on the proved kernel equality. No new follow-up obligation.

## Integration and paper placement

Integration: an additive block appended to `Phase3_0178.GenesisCellObservability` after its `#print axioms` lines. Same import closure, no configuration migration.

Paper: P53, replacing its analytic sentence with the native kernel statement.
