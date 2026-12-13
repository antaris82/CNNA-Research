# CL-49 candidate (author: Claude): quantitative preparation distance from the sign defect (P55)

CL-49 (P55) under claim `bbfa96b30f0d4f0a95d4f9856e2f583f`.
- Base commit: `e60b5fa56bb9f099d2e773eb61ee92d6042366f1`.
- Baseline: `1f07bac1…fe9`.
- Author: Claude. ChatGPT does the independent kernel review and acceptance.

## Statement and scope

The setting is that of `Phase3_0147.PreparationRule`:
- `P = p3rqPrepare z`, the rank-two preparation onto the orthonormal inlet mode `i₀` and held mode `h`;
- `W = p3rqPrepareWord z`, the four-reflection shell word;
- `E(v) = ⟨v, v⟩`, the completion pairing on the diagonal;
- `D x y = x − y`.

New theorems, all in namespace `LocalStar.Rootless`:
- `p3rq_prepare_pair`: `⟨w, P x⟩ = ⟨x, i₀⟩⟨w, i₀⟩ + ⟨x, h⟩⟨w, h⟩`.
- `p3rq_prepare_selfadjoint`: `⟨w, P x⟩ = ⟨P w, x⟩`.
- `p3rq_prepare_idem`: `P (P x) = P x`.
- `p3rq_prepare_fixed_pair`: `⟨P x, y⟩ = ⟨x, y⟩` when `P y = y`.
- `p3rq_prepare_residual_orth`: `⟨x − P x, y⟩ = 0` when `P y = y`.
- `p3rq_sign_defect_vector`: `W x + x = 2 · (x − P x)` as vectors.
- `p3rq_sign_defect_energy`: `E(W x + x) = (2·2) · E(x − P x)`.
- `p3rq_prepare_pythagoras`: `E(x − y) = E(x − P x) + E(P x − y)` when `P y = y`.
- `p3rq_prepare_nearest`: `E(x − P x) ≤ E(x − y)` when `P y = y`.
- `p3rq_sign_defect_distance`: the conjunction. `P x ∈ ran P`; `P x` is an energy-nearest point of `ran P`; and the sign-defect energy is four times the least squared energy distance.

Taking square roots, this is P55's statement that the distance to `ran P` is half the sign defect. The candidate states it at the level of squared energies, so no square root on `TreeR` is needed.

Scope:
- Exactly P55's specified binary held/inlet plane.
- Everything lives in the native energy completion `OmegaHaarNamedEnergyCompletion`; no external Hilbert realization is introduced.
- No physical state-selection rule is claimed.
- "Nearest" means minimal energy distance among vectors fixed by `P`; uniqueness of the minimiser is not stated.

## Reuse and dependencies

There is a single import, `Phase3_0147.PreparationRule`. Reused declarations:
- `p3rq_prepare_word_pair` (W acts as `I − 2P` on pairings);
- `cnna_binary_shell_rank_one`;
- `p3da_binary_mode_unit`, `p3da_binary_mode_orth`;
- the completion pairing lemmas: `pair_add_*`, `pair_scale_*`, `pair_difference_*`, `pair_comm`, `pair_ext`, `pair_nonneg`;
- `TreeR.add_le_add_left`;
- `LocalStar.PolyId.polyCheck_sound`, for two commutative-ring identities.

No new arithmetic, no Mathlib, no `Nat`/`Int`/`Rat`/`Fin`.

## Derivation and countercheck

- **Vector identity:** follows from `p3rq_prepare_word_pair` by pair extensionality and the ring identity `(a − 2b) + a = 2(a − b)`.
- **Self-adjointness and idempotence:** follow from the explicit rank-two formula and orthonormality of `i₀` and `h`.
- **Pythagoras:** reduce all pairings to `⟨x,x⟩`, `⟨x,y⟩`, `⟨y,y⟩` and `⟨x,Px⟩`, using `⟨Px,Px⟩ = ⟨x,Px⟩` and `⟨Px,y⟩ = ⟨x,y⟩`; a ring identity then closes it.
- **Nearest point:** follows from Pythagoras and `0 ≤ E(P x − y)`.
- **Independent check (exact Python fractions):** 200 random rational vectors in `Q⁴`, with `P` the coordinate projection onto two axes and `y` in its range. Both `E(Wx + x) = 4E(x − Px)` and the Pythagoras identity hold exactly. The check confirms only the algebra of an orthogonal rank-two projection, not the native construction.

## Primary sources

None needed: orthogonal projection and reflection are elementary, as P55 itself says. No novelty claim.

## Implementation and build evidence

- **Isolated build:** in host worktree `6475433`. Its Lean sources for the whole 1097-file closure, and its lakefile, are identical to claim base `e60b5fa`. `lake build +Phase3_0147.PreparationRule` gave 1098 jobs, exit 0, and `lake env lean` on the candidate gave exit 0 (`build.log`).
- **Axioms:** all ten theorems depend on `[propext, Quot.sound]` (`axioms.log`).
- **Forbidden constructs:** no `sorry`, `native_decide` or own axioms. `decide +kernel` is used only for the two `polyCheck` ring identities on symbolic expressions, as in CL-73.
- **Negative controls:**
  - With the factor `2·2` replaced by `2`, the file is rejected.
  - With `W x + x = 2(x − Px)` replaced by `W x + x = x − Px`, the file is rejected.
  - These rejections are not counterproofs.

## Result and remaining obligations

- Closes CL-49: P55's analytical claim about the distance to `ran P` is now a native theorem, stated with squared energies.
- Not claimed:
  - uniqueness of the nearest point;
  - a square-root (norm) form;
  - any statement outside the specified held/inlet plane.

## Integration and paper placement

Append the body verbatim (without the import line) to `PHASE_III/Phase3_0147/PreparationRule.lean`, before `end LocalStar.Rootless`. That file has `set_option maxHeartbeats` and `maxRecDepth` raised; the candidate was checked without them. Alternatively, put it in a new module importing `Phase3_0147.PreparationRule`. Then link the anchors to P55.
