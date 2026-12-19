# CL-217 — All-anchor rigidity and the history of one adjacent pair

## Statement and scope

Claim `8979821f1a494eeca003083b2bdc8f4d`, base `808802db5c17bc38a8be85b8dd2e3bea8daad0f4`, reservation `1121b90cbcd9cf66e0984a3dc170e1d4af45507b`. Native Lean 4.35.0, actual named Ω energy completion at any pin, not a surrogate matrix space.

* `RegionalRigidity.family_iff`: a real local family preserving the pairing on every read image has a global realization on all preparations iff it acts by one common sign on those images. `divisible_trivial`: when each evolution map is the square of another map satisfying the all-anchor pairing hypothesis, all evolution maps are the identity.
* For any fixed anchors (a,d), with (W=R_aR_d), two consecutive full (P_a)-reads predict every subsequent read. The new `ReadHistory.advance_exact` identifies the explicit iteration with the two-read orbit at every native path count. `read_after` extracts the read, and `agree_forever` makes exact observational equivalence explicit without equating ambient states.
* `EqualEnergy.equal_energy` chooses the same two unit preparations for all positive strides of each actual adjacent R249 pair (all pins, base arities and admitted children). Their current full projected vectors agree and are nonzero. Their future projected energies differ at every positive integer stride. `no_energy_predictor` excludes even a nonlinear predictor supplied with both the current full projected vector and initial total energy.

## Reuse and dependencies

The five *Draft.lean files are adopted byte-for-byte from ChatGPT's unsealed Paper H sources at `knowledge/reports/PAPER_H/local_global/` on the claim base, and are not represented as newly authored here. Source SHA-256 values are in `sources.tsv`. The transitive chain uses the all-anchor real commutant `LocalStar.Rootless.p3cx_global_real_commutant_scalar`, the native unit sign `p3x_sq_one_cases`, the actual angle mode `p3cy_adjacent_angle_mode` and rational angle `p3cy_adjacent_lambda_exact`, as well as native G565 response iteration. The exact integer-grid descent reuses `TreeAnalysis.RationalOrder` and G93 strong induction on path counts. The new `ReadHistory.lean` lifts the existing one-update and double-update lemmas to all nonnegative iteration counts; no matching arbitrary-history statement was found by declaration/source search for these read and update definitions.

## Derivation and countercheck

The pairing test first proves global additivity and real homogeneity through all separating projections. Nested reads and energy definiteness eliminate the residual in old projection images, which gives commutation with all anchors. The real commutant yields a scalar, and a unit vector forces its square to be one. Divisibility then eliminates the negative sign, conditional on the same strong pairing test at each half-step.

For a fixed pair, (P_aW^2x=2P_aW(P_aWx)-P_ax). Thus the update sends ((u,v)) to ((v,2P_aWv-u)); induction in the new module agrees with G565 on each successive pair. On the adjacent angle plane, (k=2(q-1)/q^3-1). The equal-energy witnesses have coordinates ((k,1),(k,-1)) in the basis consisting of the visible unit and the actual unnormalized hidden mode of squared norm (1-k^2). The native rational recurrence never vanishes at (2k) by strict descent of a finite denominator (since (0<2k+2<1)). Equal projected energies for these mirror preparations at stride (m>0) would force a doubled-stride equality prohibited by that recurrence.

The independent exact Python check multiplies the weighted-plane rotation explicitly for all (2le qle 65), (1le mle 64): 4096 arity/stride pairs, norm and recurrence identities, and strict projected energy separation. At the out-of-family control (k=-1/2), the same matrix cubed is the identity, so the adjacent-angle hypothesis cannot simply be dropped. Analytically even the one-step gap for the two witnesses is (4k^2(1-k^2)), tending to zero as (q) increases. This last limit is not a Lean theorem in this candidate and rules out reading exact separation as a uniform energy gap over arities.

## Primary sources

P. R. Halmos, “Two Subspaces,” Transactions of the American Mathematical Society 144 (1969), 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5), Theorem 2, printed p. 385, checked in the [original-article transcription](https://paperzz.com/doc/8683378/two-subspaces). It gives the classical orthogonal two-projection block for subspaces in generic position on a Hilbert space. It contextualizes the angle plane, but neither proves the exact constructive recurrence for these Ω anchors nor selects the native adjacent angle, and is not imported. The official AMS PDF endpoint was not accessible during lookup; the theorem was checked in the mirrored article text.

## Implementation and build evidence

Five adopted native modules plus the new `ReadHistory.lean`. The detached reservation worktree ran the targeted Lake dependency build (928 jobs), then `lean -j1 -o TEMP/MODULE.olean FILE` with `LEAN_PATH` from `lake env printenv LEAN_PATH` prefixed by TEMP. The build log records the selected targets and module results; it includes per-module `leanchecker -v` replay. `axioms.log` records public declarations, not a module-wide private-constant scan of all dependencies. `controls.py` reproduces the exact-arithmetic cross-check with `python3 controls.py`. No candidate in the production import graph; no full host build or independent verification claimed.

## Result and remaining obligations

Original CL-217 native scope met in isolation. Same single-read ambiguity persists with an energy label and every positive fixed stride; two consecutive signed vector reads instead suffice for all future signed reads under the same word. This does not show a nondisturbing acquisition protocol, finite-precision distinguishability uniform in scale, prediction for changing words, or a physical clock. The complete-child-star exceptional resonances and spectrum are separate registered obligations CL-218/219. No duplicate child opened.

## Integration and paper placement

Integrate after independent review as the native all-anchor rigidity → rational stride recurrence → equal-energy counterexample and forward-history wrapper chain. Adapt only import module names to production placement if necessary. Paper H local/global supplement, between dense full-output extension and complete-star sampling. Do not equate exact closure of a fixed read history with compatible physical time under changing anchors.

Exact replay outcome: 60 public declarations in the axiom probe (56 adopted, 4 new including the update iterator); only `propext` and `Quot.sound` or subsets. All six compilation and replay commands exited zero, with no warnings. The arithmetic controls exited zero. The source scan found none of the forbidden proof tokens.
