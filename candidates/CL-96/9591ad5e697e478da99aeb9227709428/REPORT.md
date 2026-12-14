## Statement and scope

CL-96 (Paper E, E-W2/E-W5/E-W8, EW-L1), native, Lean 4.35.0, claim 9591ad5e697e478da99aeb9227709428, base ea9272e4e9ca92733829918760a5deeb17857ed2, author Claude. Carrier: actual named Haar energy completion `H p`, actual reminimization projections `P p a`, native zero `Z p`, anchor order `OmegaHaarAnchorLE`.

- `ff_loc_anchor_read_factor_iff`: there is a function `f : H p → H p` (arbitrary: not required to be linear, continuous or computable) with `P a = f ∘ P r` iff `OmegaHaarAnchorLE a r`. The canonical decoder is `P a` itself.
- `ff_loc_anchor_read_factor_iff_kill`: the factorization condition is equivalent to the exterior-kill condition `∀ x, P r x = Z → P a x = Z`.
- `ff_loc_coarsened_read_factor`: if `read = g ∘ P r` for any type `Y` and `P a = f ∘ read`, then `OmegaHaarAnchorLE a r`.
- `ff_loc_two_reads_no_inverse`: for every pair of anchors there is no `f` with `f (P a x, P r x) = x` for all `x`.

Scope: native operational inclusion of exact anchor reads at one fixed node. No physical region, spacetime or causal identification; no claim about histories, dynamics, approximate reads or finite precision. The decoder on the image is canonical, not claimed unique off the image.

## Reuse and dependencies

Single import `Phase3_0118.RegionalAccess`. Reused: `p3acc_exterior_kill_iff` (forward direction), `p3acc_common_exterior` (two-read obstruction), `omegaHaarCompletion_reminimize_nested_down`, `omegaHaarCompletion_reminimize_zero`. Reuse search in RegionalAccess, RegionalAutonomy (`p3dp_controller_pair_factor`), GenesisObservationFactor (`ff_cell_history_factor`) and GenesisFoilAutonomy (`ff_foil_autonomy_read_no_factor`): none states decoder existence for anchor reads; the closest is `p3acc_exterior_kill_iff`, of which the factorization criterion is a strengthening (arbitrary decoder ⇒ kill) plus the constructive converse. Adopted from ChatGPT's staged draft `knowledge/reports/PAPER_E_CANDIDATES/2026-12-14-LOCALITY/NativeAccessDraft.lean`: statements unchanged; forward proof now goes through `p3acc_exterior_kill_iff` instead of re-deriving it from `p3acc_nonlocal_witness`; one added equivalence theorem.

## Derivation and countercheck

If `P a = f ∘ P r`, then `P a Z = f Z`, so `P r x = Z` gives `P a x = f Z = Z`; the existing kill criterion yields the order. Conversely the nested-down identity `P a (P r x) = P a x` gives the decoder `P a`. Coarsening composes decoders. For two reads, the common exterior vector `x ≠ Z` and `Z` have equal joint reads. Negative controls (reversed order, false single-read claim) are rejected. Toy sanity model with coordinate projections: decoder iff support inclusion, joint injectivity iff covering; 512 checks, 0 failures.

## Primary sources

Elementary factorization through a map (a function factors through `g` iff it is constant on the fibres of `g`); no external literature needed, no novelty claim for the set-theoretic principle. The content is the identification of the fibres of actual native reads.

## Implementation and build evidence

File `NativeAccessFactor.lean`, namespace `LocalStar.Rootless`. See build.log: compile and isolated `lean -o` exit 0, no warnings; all 5 declarations (including one private) [propext, Quot.sound]. No Nat/Int/Rat/Fin, Mathlib, Classical.choice, native_decide, decide or sorry.

## Result and remaining obligations

CL-96 solved as registered (three targets plus the kill equivalence). No child obligation.

## Integration and paper placement

Proposed placement: new native module (e.g. `Phase3_0212.NativeAccessFactor`) importing RegionalAccess via an additive configuration migration. Paper E, EW-L1, section 17. Anchors for the four public theorems, link to the Paper E locality profile.
