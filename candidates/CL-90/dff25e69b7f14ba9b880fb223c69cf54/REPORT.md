## Statement and scope

CL-90 (Paper E, E-W1/E-W5/E-W8/E-W9, EW-C1), native, Lean 4.35.0, claim base de7ecd8406af6a35cf75e7eb8a24535b7c26b007, author Claude. Carrier: actual TreeR channel coefficients `f : ι → TreeR QStar` and the existing layer map `ffLayerBranch code bit c s f i = (if code i = bit then c else s) * f i` (Phase3_0203).

- `ffEWLayerPath c s path f`: composition of `ffLayerBranch` along a finite list of (code, bit) pairs, first entry first; `ff_ew_layer_path_nil` (empty path = input) and `ff_ew_layer_path_cons` are definitional.
- `ff_ew_layer_branch_nonzero`, `ff_ew_layer_path_nonzero`: `c ≠ 0`, `s ≠ 0`, `f i ≠ 0` imply the path coefficient at `i` is `≠ 0`, for every finite path (including empty).
- `ff_ew_layer_branch_apart`, `ff_ew_layer_path_apart`: the same with constructive apartness `RApart _ 0` in hypotheses and conclusion.
- `ff_ew_layer_path_read_pair`: for duplicate-free `L` and `i ∈ L`, the pairing of the unit arm `ffMCArm p v k i` with the actual projected read `P(ffBufferRead v k i)(ffMCArmList p v k L (path coefficients))` equals the path coefficient at `i`.
- `ff_ew_layer_path_actual_read_nonzero`: under `c, s, f i ≠ 0` the actual read is not the zero vector.
- `ff_ew_layer_path_two_arms_coexist`: two listed arms `i, j ∈ L` with nonzero initial coefficients both have nonzero actual reads at every finite leaf (the statement holds for distinct arms in particular; distinctness is not needed as a hypothesis).
- Zero-factor exclusion: `ff_ew_layer_branch_zero_off_factor` (`s = 0`, `code i ≠ bit`), `ff_ew_layer_branch_zero_on_factor` (`c = 0`, `code i = bit`) give coefficient `0` after one layer; `ff_ew_layer_zero_factor_actual_read` gives the zero actual read after the one-layer path `[(code, bit)]` with `s = 0`, whatever `f i`.

Scope: finite depth, passive (multiplicative, non-recombining) layers on one list; no normalization is used. Not a statement about interference/recombination, interacting nested cells, limits of leaf energies, or selection of a branch.

## Reuse and dependencies

Single import `Phase3_0203.FoilLayeredEnergy` (brings Phase3_0202.FoilMultiChannelList and Phase3_0172 buffer modes). Reused: `ffLayerBranch`, `ff_mc_arm_list_read` (actual read is `S (f j) (M p v k j)`), `ff_buffer_arm_gram` (unit norm of the arm), `omegaHaarCompletion_pair_scale_right`, `omegaHaarCompletion_pair_zero_right`, `omegaHaarCompletion_scale_zero`, `TreeR.mul_ne_zero'`, `TreeR.apart_mul`. Duplicate search: no production path-composition of `ffLayerBranch` and no `ff_ew_*` declarations (grep over PHASE_III/, LocalStars/); `ffLayerLeafMass` sums energies over a code list but does not track a single arm's coefficient. Basis: ChatGPT staging draft `PassiveLayerDraft.lean` (blob 29737818, host-replayed in CLAUDE_HOST_REPLAY.md). Changes: deprecated `if_pos`/`if_neg` replaced by `simp only [h, ↓reduceIte]` (no warnings), read-pairing exposed as its own theorem, apartness form, coexistence, nil/cons equations, explicit zero-factor theorems.

## Derivation and countercheck

Induction on the path with the coefficient function generalized: each layer multiplies the coefficient at `i` by `c` or `s`; a product of two nonzero (resp. apart) reals is nonzero (resp. apart). By `ff_mc_arm_list_read` the read is the coefficient times the unit arm, and the unit arm has self-pairing `1`, so pairing returns the coefficient; a zero read would give coefficient `0`. Boundary: if the factor applied to the arm's branch is `0`, the coefficient and the read vanish after one layer, so the nonzero-factor hypotheses are essential and not artefacts. The constructive point: `≠ 0` is the weaker (double-negated) form; the apartness version is the positive witness form and needs no Markov principle. Negative controls: removing `hs` from the path theorem, and using `code i = bit` in the zero-read boundary theorem (where the on-code factor `c` is applied) are both rejected.

## Primary sources

None required: elementary multiplicative persistence on native objects. No novelty is claimed for "a product of nonzero factors is nonzero"; the content is the binding to the actual Ω multi-channel read and the explicit boundary cases.

## Implementation and build evidence

File `PassiveLayerSupport.lean` (module `PassiveLayerSupport`), namespace `LocalStar.Rootless`. Host commit c3d67db. `lake build +Phase3_0203.FoilLayeredEnergy` 1104 jobs exit 0; isolated `lean -R <tmpdir> -o` exit 0, no warnings; `#print axioms` of all 13 declarations: 10 `[propext, Quot.sound]`, 3 `[Quot.sound]` (axioms.log). No Nat/Int/Rat/Fin, Mathlib, Classical.choice, native_decide or sorry. No full build, lake check or export.

## Result and remaining obligations

Solved as registered (nonzero path coefficient and read, empty path, coexistence, explicit zero-factor exclusion), plus the apartness strengthening. No child obligation. The analytic remark in the Paper E draft (leaf energies tend to zero under normalization, `|f(i)|² ρ^d`) is not part of CL-90 and stays unformalized.

## Integration and paper placement

Proposed placement: new module (e.g. `Phase3_0211.PassiveLayerSupport`) importing Phase3_0203.FoilLayeredEnergy, via an additive configuration migration. Catalogue: anchors for the 13 declarations; Paper E chain E-W1/E-W5/E-W8/E-W9. Purely mathematical; it excludes finite passive depth alone as an exclusive-arm mechanism and says nothing about event selection.
