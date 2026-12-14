## Statement and scope

CL-92 (Paper E, E-W2/E-W7/E-W8, EW-C3), native, Lean 4.35.0, claim base 0c5c77fdcd0ff48ca9a45bed8fca561ebab0789e, author Claude. For a lateral site `g` with `g.arity = TreeN.zero`, any lag channel `f`, any `d : Bool`:

- `ffEWRegisterHistory p g f x : Bool → TreeN → TreeR QStar` is the complete register-energy history, `(b, n) ↦ E(P_{cut g b}(W^n x))` with `W = ffDRPProtectedRound p g f`.
- `ff_ew_register_history_equal`: the genuine and precursor witnesses `ffDRPRegisterGenuine p g d`, `ffDRPRegisterPrecursor p g d` have equal histories (as functions, so including the initial reads n = 0).
- `ff_ew_register_history_lags`: at every successor horizon `succ n` their signed lags `ffDRPRegisterLag p g f d` are `1` and `-1`.
- `ff_ew_lag_not_history_factor`: for every `n`, there is no `predict : (Bool → TreeN → F) → F` with `predict (H x) = lag(W^{succ n} x)` for all states `x`. No separation hypothesis.
- `ff_ew_neg_one_ne_one : (-1 : TreeR QStar) ≠ 1`, proved natively.

Scope: an information obstruction (the lag is not a function of the complete energy history), for this actual witness pair and successor horizons. Not an arrival-time witness, not a statement about which physical record fires, and not a claim about other observables.

## Reuse and dependencies

Single import `Phase3_0184.GenesisDRPProtectedBridge`. Reused: `ff_drp_register_all_energy_histories_match` (pointwise history equality for all `b`, `n`), `ff_drp_register_same_energy_different_lag` (its second component gives the lags `1`, `-1`), `cnnaMemory_iter`, `ffDRPRegisterCut`, `ffDRPRegisterLag`. Scalar API: `TreeR.ofQ_one`, `TreeR.ofQ_neg`, `TreeR.ofQ_injective`, `TOField.add_lt_add_right`, `TOField.zero_lt_one`, `TOField.lt_trans`, `TOField.lt_irrefl`. Duplicate search: no production declaration named `ffEWRegisterHistory`, `ff_ew_*`, or any `neg_one_ne_one` lemma for `TreeR` (grep over Foundation/, LocalStars/, PHASE_III/). The basis is ChatGPT's unsealed staging draft `knowledge/reports/PAPER_E_CANDIDATES/2026-12-14/TemporalHistoryDraft.lean` (blob 4d393079); changes: the hypothesis `hsep : (-1 : F) ≠ 1` is removed and discharged, the lag pair is exposed as its own theorem, the proof is shortened.

## Derivation and countercheck

History equality is function extensionality over the existing pointwise match. If `predict` existed, applying it to the equal histories of the genuine and precursor states gives `1 = lag(genuine) = predict(H genuine) = predict(H precursor) = lag(precursor) = -1`. Separation: `-1 = 1` in `TreeR QStar` lifts by `ofQ` injectivity to `-1 = 1` in `QStar`, hence `1 + 1 = 1 + (-1) = 0`, contradicting `0 < 1 < 1 + 1`. The predictor is quantified over all functions, so no measurability or computability restriction is involved. Boundary: at horizon 0 the lags are not covered (the theorem is for successor horizons, as in the source lemma). Negative controls: stating the precursor lag as `1` and replacing the separation statement by `(0 : F) ≠ 0` are both rejected (build.log).

## Primary sources

None required: the result is an elementary non-factorization argument on native Omega objects. Classical analogue (a quantity is not a function of data on which two inputs agree) is folklore; no novelty is claimed for the logical step. The content is the actual native witness pair from Phase3_0184.

## Implementation and build evidence

File `EnergyHistoryLag.lean` (module name `EnergyHistoryLag`), namespace `LocalStar.Rootless`. Host commit 625d3ba (claim base plus the claim event only). `lake build +Phase3_0184.GenesisDRPProtectedBridge` 1085 jobs exit 0; isolated `lean -R <tmpdir> -o` exit 0 with no warnings; `#print axioms` of all five declarations `[propext, Quot.sound]` (axioms.log). No Nat/Int/Rat/Fin, Mathlib, Classical.choice, native_decide or sorry. No full build, lake check or export.

## Result and remaining obligations

Solved as registered. No child obligation. The "genuine temporal event boundary" (two distinct first hits) mentioned in the Paper E draft report is a different, open research target and not part of CL-92.

## Integration and paper placement

Proposed placement: new module `Phase3_0211.EnergyHistoryLag` (or appended to a Paper E collection module) importing Phase3_0184.GenesisDRPProtectedBridge, via an additive configuration migration. Catalogue: anchors for the five declarations; link to the Paper E chain (E-W2/E-W7/E-W8). Purely mathematical statement about native objects; any temporal or physical reading stays interpretation.
