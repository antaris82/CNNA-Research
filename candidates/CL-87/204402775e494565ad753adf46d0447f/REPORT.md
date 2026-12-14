# CL-87 / P105: exact external value of the native singleton shell-energy fraction

## Statement and scope

Claim `204402775e494565ad753adf46d0447f` is bound to source commit `6ba79619822fa44f22a7ee9526f22d8a526a39ff` and baseline SHA-256 `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`. Lean 4.35.0. For every native arity parameter `b : TreeN` and each admissible anchor, branch and child in P105, write B for `count b` in the comparison. The projected-to-input energy ratio of the actual native singleton shell is exactly `ζ(2,B+3) - 1/(2*(B+2))`, and for the binary case `B=0` it is exactly `π^2/6 - 3/2`. This is a real scalar comparison, not a Born ratio, detector event law, or change to the native carrier.

The function `hurwitzSquare a` is the convergent, non-periodic Dirichlet series at s=2 and positive integer a, as required here. The proof does not substitute Mathlib's circle-parameter `hurwitzZeta` at a positive integer modulo one: that would erase the first omitted terms. The series definition is only interpreted as standard Hurwitz zeta for positive a.

## Reuse and dependencies

Reuse `Bridge.RealEvaluation.realValue`, its exact rational evaluation `real_ofQ`, real order transport, and the cofinal rational tolerances. `Phase3_0056.ShellLimit` supplies `p3bfKappa` and its actual energy identity `p3bf_kappa_energy_ratio`. The unprojected singleton energy is exactly one half by `p3be_singleton_shell_energy` and `p3bf_shell_half`. `p3cn_hurwitz_partial_identification`, `p3cn_hurwitz_square_limit` and `p3co_hurwitz_enclosure` are already native; they do not themselves give an equality with an external classical infinite sum. The external summation uses Mathlib `hasSum_zeta_two` and the standard shift/tail lemmas, from `Mathlib.NumberTheory.ZetaValues`. A related private nat-cast/inverse evaluation in CL-84 is not an importable public lemma; this candidate isolates the minimal public scalar facts in its own comparison namespace.

## Derivation and countercheck

1. Prove an iff between native rational-tolerance convergence on tree indices and ordinary real convergence on `path n`, using the actual count/path order equivalence and exact order and rational evaluation.
2. Evaluate the native reciprocal-square terms and the `p3gPrefix` finite sum, including n=0. The value becomes precisely the first n terms starting at B+3. Convert the actual native limit and compare it with the independently summable shifted series using uniqueness of limits. The finite rational correction is also derived for every B by splitting the Basel sum at B+3.
3. Identify the actual energy quotient; the native energy denominator evaluates to 1/2, so the division is justified. For B=0 the shift omits 1 and 1/4 from the usual positive Basel series and the shell correction subtracts another 1/4. The resulting constant is not ζ(2) itself. The native enclosure gives, for D=B+n+2, an external remainder between 1/(2D) and 1/D after n terms. The actual fraction is positive and at most 1/(2(B+2)).
4. An independent exact rational comparator, `finite-check.py`, tested 256 term identities, 1024 prefixes and 3072 finite-tail bounds. It is not evidence for the infinite limit or the native carrier identification.

## Primary sources

L. Euler, *De summis serierum reciprocarum*, Commentarii academiae scientiarum Petropolitanae 7 (1740), 123–134, E41. Checked §2 in [the translation of Euler's text](https://arxiv.org/abs/math/0506415), where the relation of the reciprocal-square sum to the circle is stated. The Lean proof reuses the established Mathlib series theorem, not Euler's historical derivation. For the precise conventions of the shifted Hurwitz series and recurrence, checked [NIST DLMF §25.11(i), equations 25.11.1–25.11.4](https://dlmf.nist.gov/25.11.i). No analytic continuation or novelty claim is needed.

## Implementation and build evidence

Three isolated modules in replay order: `NativeScalarLimit`, `OmegaHurwitzSquare`, `OmegaShellFraction`. Main endpoints: `evaluated_native_limit_iff`, `real_hurwitz_partial`, `native_hurwitz_value`, `actual_shell_fraction_hurwitz`, and `actual_shell_fraction_basel`. From the pinned bridge, run `lake env lean --root=<dir> -o <dir>/<module>.olean <dir>/<module>.lean` in that order with `LEAN_PATH=<dir>`. `build.log` records versions, scoped source-diff preflight and clean exits for all three files. The first targeted dependency run completed 4288 Lake jobs (`targets.log`); no full project build or host integration is claimed. `axioms.log` contains 22 probes for the public named declarations; only allowed comparison axioms occur. The temporary probe is not part of the production graph.

## Result and remaining obligations

Resolved as an isolated comparison candidate, subject to independent review and integration. No new required child was found. The native Ω statements, choice of sector and counts are unchanged. Neither the Basel identity nor this energy computation establishes an exclusive outcome, a statistical frequency, a physical law, or a full complex-analytic Hurwitz-zeta formalization.

## Integration and paper placement

Register only in the comparison project near `Bridge.RealEvaluation`, with qualified intra-candidate imports, retaining the native results and external evaluation as separate statuses. Bind the actual shell energy quotient, finite-sum transport and external limit to P105 for mathematical D1/D2 comparison; do not mark as a native paper release solely from this submission.
