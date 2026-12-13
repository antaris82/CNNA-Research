# CL-54 candidate (author: Claude): optimal 1/6 bound for scalar snapshot predictors (P57)

CL-54 (P57) under claim `ca72e2f9b5cd49b5ba3c2e4c784b2027`.
- Base commit: `300e2742e879b64b334e268867dc444e8faa3dc7`.
- Baseline: `1f07bac1…fe9`.
- Author: Claude. ChatGPT does the independent kernel review and acceptance.

## Statement and scope

The setting is that of `Phase3_0160.GenesisRegionalReduction`:
- the regional view `ffRegionalView z`, made of both cut projections, all bank-marker pairings and the total self-pair energy;
- the fixed step `A = ffAutoDual z`;
- the next left dual weight `ffDualWeight z false 1 (A x)`.

The pair consists of the entry unit state `ffEntryUnitState z` and its swapped partner `ffRegionalSwappedUnit z`. Both are normalized, both have the same view, and their next left weights are `4/9` and `1/9`. All three facts are existing theorems.

New declarations, all in namespace `LocalStar.Rootless`:
- `ffRegionalSnapshotSixth` = `1/6`, and `ffRegionalSnapshotMidpoint` = `5/18`. Both are native rationals embedded by `TreeR.ofQ`.
- `ff_regional_snapshot_gap`: `4/9 − 1/9 = 1/6 + 1/6`.
- `ff_regional_snapshot_error_lower`: take any `P : FFRegionalView z → TreeR QStar` and any `ε`. If `|P(view) − next weight| ≤ ε` holds on both states of the pair, then `1/6 ≤ ε`.
- `ff_regional_snapshot_error_lower_normalized`: if `ε` bounds the error of `P` on every normalized state (`B x x = 1`), then `1/6 ≤ ε`. This is the worst-case form.
- `ff_regional_snapshot_error_attained`: the constant predictor `5/18` has error exactly `1/6` on both states.
- `ff_regional_snapshot_optimal`: the conjunction of the lower bound with the existence of a predictor that attains it, so `1/6` is optimal on the pair.

The absolute value is `LocalStar.SComplex.absR` on `TreeR QStar`. The worst-case error is stated constructively, as "every common bound `ε` satisfies `1/6 ≤ ε`", not through a maximum.

Scope, as in P57:
- The optimality statement concerns the stated pair only. It does not claim that `1/6` is the worst case over all normalized states, which could be larger.
- The predicted quantity is a scalar weight. No stochastic law, density matrix or CP map is involved.
- This file says nothing about the quotient-autonomy and boundary-alphabet parts of P57.

## Derivation and countercheck

- **Lower bound:** combine `ff_entry_unit_registered_weights`, `ff_regional_swapped_unit_weights` and `ff_regional_swapped_unit_same_view`. The triangle inequality `absR_sub_triangle` then gives `4/9 − 1/9 ≤ ε + ε`. Halve this with a strict-order argument, the same as CL-73's `cl73_half_le`.
- **Rational identities:** proved by the bank-ratio lemmas of `Phase3_0158.SharedRecordBankScalarQ` (`bankRat_add`, `bankRat_sub`, `bankRat_rescale`), with `TreeN` equalities settled by `decide`.
- **Rejected route:** a first attempt evaluated these identities with `decide +kernel` on `QStar`. It ran out of memory at about 6 GB on the host and is not used.

## Reuse and dependencies

There is a single import, `Phase3_0160.GenesisRegionalReduction`. `absR` comes in through the existing closure; the module `LocalStar.BarycentricRealFlow` is already in it.

Reused declarations:
- `ff_entry_unit_registered_weights`, `ff_regional_swapped_unit_weights`, `ff_regional_swapped_unit_same_view`;
- `ff_entry_unit_state_energy`, `ff_regional_swapped_unit_energy`;
- `absR`, `le_absR`, `absR_sub_comm`, `absR_sub_triangle`, `absR_ofQ`;
- `bankRatQ` and its lemmas; `TreeR.ofQ_add`, `TreeR.ofQ_neg`;
- `natCast_nonneg`, `inv_pos`, `natCast_pos`, `TreeN.zero_lt_succ`.

No new arithmetic, no Mathlib, no `Nat`/`Int`/`Rat`/`Fin`.

## Primary sources

None needed. The bound is the elementary midpoint argument for two targets at distance 1/3. No novelty claim. P57 cites Pollock et al. 2018 only for the surrounding Markov discussion, not for this step.

## Implementation and build evidence

- **Isolated build:** in host worktree `6475433`. Its Lean sources for the whole 1164-file closure, and its lakefile, are identical to claim base `300e274`. `lake build +Phase3_0160.GenesisRegionalReduction` gave 1165 jobs, exit 0, and `lake env lean` on the candidate gave exit 0 (`build.log`).
- **Axioms:**
  - `ff_regional_snapshot_gap`: `[Quot.sound]`;
  - the other four theorems: `[propext, Quot.sound]` (`axioms.log`).
- **Forbidden constructs:** no `sorry`, `native_decide`, `decide +kernel` or own axioms.
- **Negative controls:**
  - With the threshold `1/6` replaced by `1/5`, the file is rejected (six errors).
  - With the midpoint `5/18` replaced by `4/18`, the attainment proof is rejected.
  - These rejections are not counterproofs.
- **Independent check:** with exact Python fractions, `4/9 − 1/9 = 2·(1/6)` and `|5/18 − 4/9| = |5/18 − 1/9| = 1/6`. On a grid of 181 predictor values in `[−1, 1]`, no value has a worst error below `1/6`.

## Result and remaining obligations

- Closes the native quantitative part of P57: the optimal constant 1/6 on the stated pair, both as a two-state bound and in worst-case form over all normalized states.
- Still open, and not claimed here:
  - the worst-case error over all normalized states, which may be larger;
  - any stochastic or density-matrix reading.
- The profile text calls this obligation CL-54's "canonical future-view quotient scope". That part is already formalized by `ffRegionalFutureSetoid`, `ffRegionalAdvance` and `ff_regional_advance_read` in the same module. This candidate does not change it.

## Integration and paper placement

Append the body verbatim (without the import line) to `PHASE_III/Phase3_0160/GenesisRegionalReduction.lean`, before `end LocalStar.Rootless`. Alternatively, put it in a new module that imports that one. Then link the new anchors to P57.
