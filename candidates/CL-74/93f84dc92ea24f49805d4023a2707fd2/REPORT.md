# CL-74 candidate (author: Claude): Steklov-isospectral Omega tripods (P92)

CL-74 (P92) under claim `93f84dc92ea24f49805d4023a2707fd2`.
- Base commit: `57218766df74a9da9e768afdf585b6d6d36d3626`.
- Author: Claude. ChatGPT does the independent kernel review and acceptance.

## Statement and scope

All of it is native, on the actual rootless tree `Ω = OmegaNode TreeN.zero` and the actual labelled finite DtN matrix `omegaFiniteDtNMatrix`. Namespace `LocalStar.Rootless`.

**Adjugate form.** `tripodDtN_adjugate` covers three distinct terminals `x₁, x₂, x₃` with anchor `x₁` and Green values `p = G(x₂,x₂)`, `q = G(x₂,x₃) = G(x₃,x₂)`, `r = G(x₃,x₃)`. With `Δ = p r − q²`, each of the nine DtN entries times `Δ` is explicit:
- `D₂₂Δ = r`, `D₃₃Δ = p`, `D₂₃Δ = D₃₂Δ = −q`;
- `D₁₂Δ = D₂₁Δ = −(r − q)`, `D₁₃Δ = D₃₁Δ = −(p − q)`;
- `D₁₁Δ = (r − q) + (p − q)`.

**Embeddings.** Two actual Omega tripods around `spine 0`:
- `A`, arms 1, 4, 4: `spine 1`, `side 0 1 [0,0,0]`, `side 0 2 [0,0,0]`;
- `B`, arms 2, 2, 5: `spine 2`, `side 0 1 [0]`, `side 0 2 [0,0,0,0]`.

`tripod_terminal_distances` computes the terminal distances natively: `5, 5, 8` for A and `4, 7, 7` for B, so the multisets differ. `tripodA_distinct` and `tripodB_distinct` confirm the terminals are distinct.

**Green values.** `tripodA_green` gives `5, 1, 5`; `tripodB_green` gives `4, 2, 7`. In both cases `Δ = 24`.

**Spectral certificate.** `tripodA_dtn_eigen` and `tripodB_dtn_eigen` give explicit eigenvectors of the actual DtN matrices, with eigenvalues `0`, `inv 4` and `inv 2`:

| | eigenvalue 0 | eigenvalue 1/4 | eigenvalue 1/2 |
|---|---|---|---|
| A | (1,1,1) | (0,1,−1) | (2,−1,−1) |
| B | (1,1,1) | (1,1,−2) | (1,−1,0) |

`tripod_eigenvectors_orthogonal` shows both eigenbases are orthogonal. Hence both actual DtN matrices have spectrum `{0, 1/4, 1/2}`, with equal trace, principal-minor sum and determinant. Their positive spectral zeta functions agree as finite sums over the same eigenvalues; this is not stated as a separate theorem.

Scope:
- The full labelled matrices differ and recover the labelled hull (the existing `r197DtN_common_labelled_hull`). Only the unlabelled spectrum agrees.
- No claim about continuum or planar Steklov rigidity, and no historical-novelty claim.
- The literature in P92 was not re-read for this candidate.

## Reuse and dependencies

Imports: `Rootless_Global.G741LabelledDtNReconstruction` and `LocalStar.PolyIdentity`. Reused declarations:
- `omegaFiniteDtNMatrix` and `omegaFiniteDtNMatrix_symmetric`;
- `r190DtN_green_column_action` (Green column inverse);
- `r190Green_common_edge_count`, `r190Green_anchor_zero`;
- `omegaCurrentValue_terminal_total_zero` (zero row sums);
- `omegaTerminalImpulse_self`/`_other`, `omegaComputedDistance`, `r190CommonAnchorEdges`;
- `polyCheck_sound`.

No new arithmetic and no Mathlib.

## Derivation and countercheck

- **Entries:** the Green-column relation `Σ_v G(t,v) D(v,w) = δ_tw` (for `t, w ≠ x₁`) gives a `2 × 2` system, solved through the adjugate by a ring identity. Symmetry and zero row sums then give the anchor row and column.
- **Concrete values:** distances, common anchor edges and the closed integer identities are evaluated with `decide`. The integer identities are decided in QStar without inverses, under `maxRecDepth 40000`.
- **Eigen equations:** each row is checked after multiplying by `Δ = 24`, then cancelled with `inv Δ`.
- **Independent check (exact Python fractions), by a different route:** the Schur complement of the unit-edge path-tripod Laplacian onto the three terminals gives
  - A: `[[1/3, −1/6, −1/6], [−1/6, 5/24, −1/24], [−1/6, −1/24, 5/24]]`;
  - B: `[[7/24, −5/24, −1/12], [−5/24, 7/24, −1/12], [−1/12, −1/12, 1/6]]`.
  
  These are exactly the adjugate values above divided by 24.

## Primary sources

P92 cites doi:10.1016/j.laa.2022.03.018 and doi:10.1007/s13163-023-00480-3. They were not re-read for this candidate. The result here is a concrete native certificate; no literature claim is added.

## Implementation and build evidence

- **Isolated build:** in host worktree `00a0680`, identical to claim base `5721876` outside `knowledge/`. Building the two imports gave 320 jobs, exit 0, and `lake env lean` on the candidate gave exit 0 (`build.log`).
- **Axioms (`axioms.log`):**
  - DtN, adjugate, Green and eigen theorems: `[propext, Quot.sound]`;
  - distances: `[propext]`;
  - orthogonality: `[Quot.sound]`;
  - node definitions and distinctness: none.
- **Forbidden constructs:** no `sorry`, `native_decide` or own axioms. `decide +kernel` is used only for symbolic `polyCheck` ring identities.
- **Negative controls:**
  - With the eigenvalue `1/4` replaced by `1/2` for the A eigenvector (0,1,−1), the file is rejected.
  - With `side 0 1 [0]` changed to `[0,0]` in B, so the distances become wrong, the file is rejected.
  - These rejections are not counterproofs.

## Result and remaining obligations

Closes CL-74: actual Omega tripod embeddings and an exact native spectral certificate, i.e. an isospectral pair of actual DtN matrices with different terminal distance multisets. No follow-up needed.

## Integration and paper placement

New module, e.g. `Phase3_0210.TripodIsospectral`, registered through a configuration migration. Then link the anchors to P92.
