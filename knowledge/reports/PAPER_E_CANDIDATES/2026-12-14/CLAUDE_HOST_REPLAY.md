# Claude host replay of the EW-C1/EW-C2/EW-C3 drafts (2026-12-14)

Independent host evidence for the unsealed ChatGPT drafts staged in this directory. This is **not** a candidate, seal, review event or registration: the drafts still have no canonical CL task, and no actor has reserved or authored them. The draft files were not modified.

## Inputs

- Host commit 30bb92b (main), Lean 4.35.0 (`lean-toolchain`).
- Git blobs: PassiveLayerDraft.lean 29737818…, ComplementaryCounterDraft.lean 83242425…, TemporalHistoryDraft.lean 4d393079… (the 757c7ea direction fix is included).
- Targeted build: `lake build +Phase3_0203.FoilLayeredEnergy +Phase3_0206.GenesisDRPResidualCoupling +Phase3_0184.GenesisDRPProtectedBridge`, 1106 jobs, exit 0. No full build, no `lake check`, no export.

## Kernel results (`lake env lean <draft>` in a disposable copy)

| Draft | Exit | `#print axioms` | Warnings |
|---|---|---|---|
| PassiveLayerDraft | 0 | 3/3 [propext, Quot.sound] | 2 deprecations (`if_pos`, `if_neg` in `ff_ew_layer_branch_nonzero`) |
| ComplementaryCounterDraft | 0 | 3/3 [propext, Quot.sound] | none |
| TemporalHistoryDraft | 0 | 2/2 [propext, Quot.sound] | none |

The draft's concern about `ew_complement_input` and the order lemmas does not materialize: everything elaborates as written.

## Controls

- Negative: flipping the asserted counts of `ff_ew_parallel_left_below` to `(one,o)` fails (unsolved goals). Dropping `hs` from `ff_ew_layer_path_nonzero` leaves the induction unprovable without `sorry` (`sorryAx` appears in the axiom profile). Both are controls of the proofs, not counterexamples to the statements.
- The extra premise `hsep : (-𝟙 : F) ≠ 𝟙` of `ff_ew_lag_not_history_factor` is dischargeable natively: `ff_ew_neg_one_ne_one` (via `ofQ_neg`, `ofQ_one`, `ofQ_injective` and `0 < 1+1` in QStar) and the unconditional corollary `ff_ew_lag_not_history_factor_closed` compile with [propext, Quot.sound]. Proposed text: `EWC3_CLOSE_SEPARATION.patch` (handed to the owner; not applied here).

## Independent recomputation of the analytical EW-C2 claims (Python `fractions`, separate code from rational_cascade.mjs)

- 5850 seed/weight cases (q = 1..25, m = 0..q, j = 0..q−1), 3q steps each (the script uses q): exactly one count per step, both residues strictly inside (0,1) and summing to 1, |C_L(N) − Nw| < 1, period q with C_L(q) = m. 0 violations.
- 300 collision seeds r = 1 − w (0 < m < q): both inputs equal 1 exactly.
- Timing sign: for every q ≤ 25 and 0 < m < q, seeds j = 0 and j = q−1 give opposite signs of r + w − 1. 0 violations.
- Two-layer cascade (weights 9,16; codes (0,1),(0,1); c² = 9/25, s² = 16/25; seed 1/(2Q) at each node): leaf fractions (193,144,144,144)/625 and counts after 4096 root activations (1264,944,944,944), matching results.json.
- Hand derivations checked: t_R − t_L = (r+w−1)/(w(1−w)); e_u = p_u e_v + δ_u gives |e_u| < d along a depth-d path.

## Review remarks (proportionate)

1. EW-C1 states persistence as `≠ 𝟘`. The constructively stronger form with apartness (c # 0, s # 0, f i # 0 ⇒ coefficient # 0, via `TreeR.apart_mul`) costs the same and is the appropriate form for a "nonzero arm persists" statement. Mathematically elementary (a product of nonzero factors); its value is the binding to the actual `ffMCArmList` read.
2. EW-C2's Lean part is the one-step branch theorem only. Integer-grid invariance, telescoping and the q-period are analytic so far and are the natural next native endpoints, as the report says.
3. EW-C3 is correct as stated: it concerns this genuine/precursor pair, the channel d and horizons succ n. It is an information obstruction, not an arrival-time witness.
4. The deprecation warnings should be removed before sealing (e.g. `simp only [h, ↓reduceIte]` or the Lean-suggested replacement).

## Status

Evidence level: isolated host compilation of unbuilt drafts plus an independent numeric recomputation. Not sealed, not reviewed as a candidate, not integrated. Per CHATGPT_WORKFLOW §"Mandatory formalization handoff", canonical registration (exact CL targets) is still outstanding and belongs to ChatGPT; afterwards an eligible Dot or Claude author reserves, adopts, seals and submits.
