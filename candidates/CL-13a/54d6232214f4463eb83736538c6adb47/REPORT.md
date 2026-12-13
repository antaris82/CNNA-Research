# CL-13a — Exact real unit drainage and LPO

## Statement and scope

P48, native Lean 4.35.0. Claim `54d6232214f4463eb83736538c6adb47` at source base `67ab43efd15d20819da0d03da1109c8e71a8b3d4`; reservation `e25642c84d032e0a56f30a9f4497a4c0871c7333` adds only the claim event. Historical baseline SHA-256 `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`.

For each `K : Type` with `TOField K`, including `QStar`, let the inputs belong to the existing Cauchy quotient `TreeR K` and the counts to the native unary-word carrier `TreeN`. The proposition
```text
forall x : TreeR K, 0 <= x -> x <= 1 ->
  exists n : TreeN, exists r : TreeR K, natR n + r = x and 0 <= r and r < 1
```
is equivalent to `TreeR.LPO`. This is a proposition about existence of an exact half-open decomposition, not an extracted algorithm. Under the interval hypotheses any witness is uniquely `(0,x)` in the strict subunit case, or `(1,0)` at equality. For nonnegative rational input, the already implemented rational counter embeds into this exact specification without an LPO assumption.

## Reuse and dependencies

- `Phase3_0183.GenesisDRPCountBridge`: `LocalStar.Rootless.ffDRPUnitCount : QStar → TreeN × QStar`, `ff_drp_unit_count_spec` for every nonnegative rational input. The embedding uses `TreeR.natR`, `TreeR.ofQ_add`, `TreeR.ofQ_le_ofQ`, and `TreeR.ofQ_lt_ofQ`.
- `TreeAnalysis.ApartnessStrength`: `TreeR.LPO` quantifies Boolean tests on `TreeN`; `TreeR.markovReal K p` is the Cauchy real of the dyadic first-hit test; `TreeR.exists_true_of_markovReal_apart` and `TreeR.none_of_markovReal_eq_zero` give the respective positive-hit and all-false conclusions. `markovSeq_nonneg`, `eps_le_one`, and `seqNonneg_of_eventually_nonneg` prove its actual interval bounds.
- `TreeAnalysis.FoundationsClosure`: `TreeR.trichotomy_iff_lpo : TreeR.Trichotomy K ↔ TreeR.LPO`. This supplies the implication from LPO, but does not state the drain criterion.
- Checked the P48 catalogue, Change List, and Lean identifiers for exact drain, LPO, and the Markov probe. Existing `GenesisDRPRecordLogic` and `FoilSkyLogicalCalibration` concern other predicates. `Phase3_0064.NamedPremiseReduction` contains a positive-probe iff, but the simpler proof uses the directly imported apartness theorem. No candidate for the exact decomposition was found in the inspected source scope.

## Derivation and countercheck

If the unary count is empty, the balance gives `r=x` and the strict remainder bound gives `x<1`. Every nonempty unary count has `natR n ≥ 1`. Since `r≥0`, balance forces `1≤natR n≤x≤1`, hence `x=1`, `n=1` by injectivity, and `r=0` by cancellation. Conversely the two classified witnesses satisfy the spec. Disjointness by strict irreflexivity proves uniqueness.

For a Boolean test `p`, use the existing dyadic probe `m=markovReal K p∈[0,1]` and drain `x=1-m`. The strict branch gives `m>0` by the exact identity `1-x=m`, hence a genuine first-hit witness. The equality branch gives `m=0`, hence all-false. This is stronger than returning merely a negated equality. In the converse direction apply the existing trichotomy at `x` and `1`, excluding only the greater branch by the hypothesis `x≤1`.

The endpoint is essential. If the residual interval is changed to `[0,1]`, the trivial witness `(0,x)` works for every input in the test range, even at `x=1`. The closed-remainder existence is independently kernel-checked. This does not invalidate the rational implementation, whose ordered input already supplies the relevant comparisons.

## Primary sources

- Douglas Bridges and Fred Richman, *Varieties of Constructive Mathematics* (Cambridge University Press, 1987), Chapter 1, p. 4, [publisher's scanned excerpt](https://assets.cambridge.org/97805213/18020/excerpt/9780521318020_excerpt.pdf#page=4), [chapter DOI](https://doi.org/10.1017/CBO9780511565663.002). Checked their binary-to-real dyadic encoding and trichotomy equivalence. The native proof instead reuses the already constructed first-hit real and specializes the decision to exact unit balance at the upper endpoint.
- Hannes Diener, *Constructive Reverse Mathematics*, v1.3 (2020), [arXiv:1804.05495v3](https://arxiv.org/abs/1804.05495v3), §1.2.1, Proposition 1.2.1(1), printed p. 13. Checked the LPO/trichotomy benchmark cited by P48; it is not an assertion about the CNNA counter. No novelty or physical interpretation is claimed from the comparison.

## Implementation and build evidence

One isolated module, `GenesisDRPExactRealDrain.lean`. Public endpoints in `LocalStar.Rootless`: `ffDRPExactRealDrainSpec`, `ffDRPExactRealUnitDrain`, `ff_drp_exact_real_drain_cases`, `ff_drp_exact_real_drain_unique`, `ff_drp_exact_unit_threshold`, `ff_drp_exact_real_unit_drain_iff_lpo`, `ff_drp_closed_remainder_unit`, and `ff_drp_exact_real_drain_rational_agreement`.

`dependencies.log` records the actual targeted dependency run, including the exploratory `NamedPremiseReduction` target that was not imported by the final candidate. `build.log` records the minimal rerun, independent isolated candidate check, toolchain and exact repository binding. `axioms.log` records all eight public declarations and the three private helpers via a transient probe of the same candidate source. The validation command rejects any axiom outside `propext`, `Quot.sound`. The first interactive check used the wrong qualifier for `seqNonneg_of_eventually_nonneg`; correcting it to the actual existing unqualified declaration removed all errors. No Mathlib, `classical`, `native_decide`, `sorry`, or new axioms. No default project build, integration or full kernel replay.

## Result and remaining obligations

The exact proposition-level CL-13a obligation is proved in the isolated candidate. Logical strength of approximate counts and Type-valued executable total extraction are not consequences of this theorem and were already explicitly outside this task; no new blocking child is needed. CL-13's separate approximate calibration is not replaced. Exact rational or certified count balance is not a physical detector or an event-selection law.

## Integration and paper placement

Register only after independent verification and acceptance, with the isolated file unchanged, e.g. as `Phase3_0183.GenesisDRPExactRealDrain`. Keep both imported dependencies explicit. Record the new fact as a separate exact-scope logical-strength claim linked to P48 and the constructive logic companion B; do not broaden the already released rational P48 guarantee or infer measurement claims. Capture the integrated commit and scoped evidence in the shared catalogue during the integrator's release step.
