# CL-69 candidate, part 1 (author: Claude): general-arity compression, rank-two defect, non-ideal kernel (P84)

CL-69 (P84) under claim `56f83ae5805648bca43c68fe251b5f87`.
- Base commit: `51186e34ecc7eba077be6ab574c6d379b4349f88`.
- Author: Claude. ChatGPT does the independent kernel review and acceptance.

This is a partial candidate. The general generation theorem and the `gl_(b−1)` identification are not in it. They are registered as a blocking follow-up of CL-69 (see "Result and remaining obligations").

## Statement and scope

Carrier: the actual star `Op b = LV b → LV b → QStar` at every arity `b`.
- `P = pFull b = respP (all children)` is the existing center-eliminated response.
- `Q = I − P`.
- `C(X) = P X P`.

New namespace `LocalStar.PLieG`, 46 theorems. The main ones:
- `pFull_symm`, `pFull_idem`: `P` is symmetric and `P² = P` (every `b`).
- `compressG_add`, `compressG_sub`, `compressG_idem`: `C` is additive and idempotent.
- `compressG_mul`: `C(XY) = C(X)C(Y) + P X Q Y P`, for all `X`, `Y`.
- `compressG_comm`: `C([X,Y]) = [CX, CY] + (P X Q Y P − P Y Q X P)`, for all `X`, `Y`.
- `rowZero_mul_qFull`: for row-zero `X`, `X Q = (X e_center) ρᵀ` with `ρ = (1, −1/b, …, −1/b)`.
- `mixedG_rank_one`: for row-zero `X`, `P X Q Y P = (P X e_center)(ρᵀ Y P)`.
- `compressG_comm_rank_two`: for row-zero `X`, `Y`, the commutator defect equals `(P X e_c)(ρᵀ Y P) − (P Y e_c)(ρᵀ X P)`, an explicit difference of two outer products, so its rank is at most 2.
- `compressG_kernel_not_ideal`: for every child `c` of an arity `b ≠ 1`, take `a_c = P e_c` and `r = b e_center − 1_children`. Then:
  - `X_c = a_c rᵀ` and `Y_c = r a_cᵀ` both lie in `FullLie.DoubleZero` and in `ker C`;
  - `C([X_c, Y_c])` has `(c,c)` entry `b(b+1)(1 − 1/b)² ≠ 0`, made exact by `compressG_comm_witness` and `rVec_norm`;
  - so `ker C ∩ DoubleZero` is not a Lie ideal.
- `compressG_four`: at `b = four`, `compressG` is the existing `PLie.compressFullToP`.

Scope:
- The defect identity holds for all operators, with `Q = I − P`.
- The rank bound needs only zero row sums of `X` and `Y`. `FullLie.DoubleZero` includes them.
- At `b = four`, the file's existing `Qfull` is `uDZ − P`, not `I − P`. The two differ by `(1/(b+1))J`, which row-zero operators annihilate, so on `DoubleZero` they give the same defect. This bridge is not stated as a theorem here.
- The non-ideal witness needs `b ≠ 1` and a child `c`, i.e. `b ≥ 2`. For `b = 1`, `P = 0` (the existing `respP_singleton`), as P84's scope says.
- The rank bound is on the defect, not on all commutators.
- No quotient Lie algebra and no identification with a global regional `P`.

## Reuse and dependencies

There is a single import, `LocalStar.ResponsePLieClassification`. Reused declarations:
- `respP`, `respP_symm`, `respP_row_sum`, `act_respP_leaf`, `meanA`;
- `card_eq_sum`, `card_ne_zero`, `sumC_one`;
- `Origin.opMul_assoc`, `opMul_add_left/right`, `opMul_sub_left/right`, `sumV_*`, `sumV_dV`, `dV_symm`, `sumC_mul_delta`, `delta_self`;
- `FullLie.DoubleZero`, `RowZero`, `FullLie.pivot_ne_zero'`, `PLie.compressFullToP`.

No Mathlib, no `Nat`/`Int`/`Rat`/`Fin`, and no new arithmetic.

## Derivation and countercheck

- **Idempotence:** `act_respP_leaf` reduces the product to subtracting the retained mean. The column of `P` has mean zero by symmetry and zero row sums.
- **Defect:** insert `I = P + Q` into `P X Y P` and use associativity together with `P² = P`.
- **Rank one:** for row-zero `X`, the sum over children is `−X(u, center)`, which gives the column `X e_center` times `ρ`.
- **Witness:** `P r = 0` and `rᵀ P = 0`, while `P a_c = a_c`. Hence `C(X_c Y_c) = (r·r) a_c a_cᵀ` and `C(Y_c X_c) = 0`, with `r·r = b(b+1)`.
- **Independent check (exact Python fractions):**
  - for `b = 1, 2, 3, 5`: idempotence, the full defect identity for 20 random rational `X`, `Y`, and the rank-one form of `X Q` for row-zero `X`;
  - the witness value `b(b+1)(1 − 1/b)²`: `3/2` (b=2), `16/3` (b=3), `96/5` (b=5).

## Primary sources

None needed: the defect identity and the rank bound for a projector with a low-rank complement are elementary. P84 itself cites none. No novelty claim.

## Implementation and build evidence

- **Isolated build:** in host worktree `49cb953`, identical to claim base `51186e3` outside `knowledge/`. `lake build +LocalStar.ResponsePLieClassification` gave 90 jobs, exit 0, and `lake env lean` on the candidate gave exit 0 (`build.log`).
- **Axioms:** 46 theorems, all within `[propext, Quot.sound]`; `compressG_four` only `[Quot.sound]` (`axioms.log`).
- **Forbidden constructs:** no `sorry`, `native_decide`, `decide` or own axioms.
- **Negative controls:**
  - With the defect sign reversed, the file is rejected.
  - With the hypothesis `b ≠ 1` dropped from the non-ideal theorem, the file is rejected.
  - These rejections are not counterproofs.

## Result and remaining obligations

Closes the parts of P84's general-arity claim about the corner kernel and the defect:
- the general compression and its linearity and idempotence;
- the exact commutator defect;
- the rank-two form on row-zero operators;
- the non-ideal kernel for every `b ≥ 2`.

Still open, registered as a blocking follow-up of CL-69:
- the general generation theorem `LieGen PFamG X ↔ PDoubleZero X` for inhabited arity `b`, with `PFamG` the general response family;
- the product- and bracket-preserving bijection of that carrier with `gl_(b−1)` over `QStar`;
- the planned route: pair responses `P_{ib}` and their polarizations generate the symmetric part, and commutators `[P_{ib}, P_{jb}]` generate the skew part.

The `b = four` theorems `lieGen_PFam_iff` and `lieGen_PFam_gl3` are unchanged.

## Integration and paper placement

Add a new module `LocalStar.ResponsePLieGeneral`, i.e. `LocalStars/Algebra/LocalStar/ResponsePLieGeneral.lean`. It needs the `module`, `public import` and `@[expose] public section` header of the neighbouring files, plus registration in the lakefile globs. It contains the candidate body verbatim. Then link the anchors to P84.

An append to `ResponsePLieClassification.lean` is also possible. That file is a `module` file, so `public section` visibility has to be checked.
