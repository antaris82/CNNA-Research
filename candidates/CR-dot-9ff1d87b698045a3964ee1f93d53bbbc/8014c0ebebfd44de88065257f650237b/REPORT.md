# Bounded-word denominator and weighted residual on the actual Ω edge

## Statement and scope

Task: `CR-dot-9ff1d87b698045a3964ee1f93d53bbbc`, non-blocking CL-213 follow-up.
Published reservation: `8014c0ebebfd44de88065257f650237b`; claim source `427017a81009fc53b8378a319aa3444419fee66a`; claim baseline SHA-256 `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`.
## Reuse and dependencies

Replay source revision: `32e52189157693b0d19a2a486c9e9f16267c5b69`. All reused support sources, including the preceding sealed diagonal-gain attempt, are pinned in `replay_sources.tsv`. The new files are an isolated proof candidate, not production imports.

## Derivation and countercheck

| Module | Result |
| --- | --- |
| RegisterCoefficientGrid | Pull/read grid rules for native register operations, including selection, block and delay. |
| ProjectedCoefficientGrid | Compatible finite denominator for tail, feed and masked projection coefficients. |
| SeedPlacementGrid | Native seed and placed-profile grid constructions. |
| MaskedRateGrid | Closed gains and nonzero native denominator transport. |
| ActualWordGrid | Actual Ω reflection and arbitrary finite word action preserve a grid profile. |
| FiniteWordGrid | One integer denominator for all words from a fixed finite cut alphabet and length budget, uniformly over a fixed read depth. |
| SelectedEdgeGrid | On the actual comparison edge: one common nonzero integer scale for every permitted word. Clears the quadratic residual and gives a weighted energy-error lower bound for all words within that same budget. |

The new endpoint `SelectedEdgeGrid.finite_actual_word_weighted_floor` uses the common read denominator K and a common coefficient denominator A; the residual scale is A·K². It does not choose a minimum of the word errors. It uses the original selected edge and unchanged start, transport target, and energy on the actual Ω carrier. Clearing of the fixed rational coefficients uses native quotient witnesses. The earlier finite-minimum theorem and the earlier individual rationality/no-exact-match result are not repeated. The one-dimensional test is a certificate for this selected edge, not a simultaneous plane operator estimate.

## Result and remaining obligations

The finite alphabet and word budget are fixed. The resulting integer scale can grow with the permitted family and budget; this package gives no uniform rate when either grows, no prescribed continuum error accumulation bound, and no intrinsic choice of word or clock. The parent follow-up therefore remains partial and requires independent verification.

## Implementation and build evidence

Replay with Lean 4.35.0 using `bash replay.sh.txt <clean pinned checkout> <pinned Lake Lean object cache>`. The script starts in a fresh temporary directory, validates the byte hashes of reused sources, raises source warnings to errors, builds each module, invokes `leanchecker` on all seven candidates, and audits every constant by originating module. The audit source is a host-only text fixture, not an import of the seven proof modules.

Checked locally: all seven candidate modules compiled at warning-as-error and passed Lean kernel replay. The combined module-origin scan enumerated 146 constants, including private and generated declarations, and accepted only propext and Quot.sound.

## Primary sources

The formal primary sources are the pinned repository modules listed in replay_sources.tsv. No external empirical or historical claims are needed.

## Integration and paper placement

Paper H, a non-blocking CL-213 follow-up. Future integration should keep these isolated proofs in a new support unit only after independent verification. This package makes no production-file changes.
