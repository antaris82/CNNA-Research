# Actual Ω sector edge recurrence from rational boundary means

## Statement and scope

CR-dot-9ff1d87b698045a3964ee1f93d53bbbc, nonblocking successor-execution child of CL-213. Claim 38fab5d14c2849129bfb806639548d6d. BASE 856862ff49ed0ea8b0729695270463636eee2815; isolated reservation child ab298f4c3ed98c335ca962b17e26a751faf59aee. Native `QStar`, `TreeR QStar`, named Ω energy completion and the actual G551 sector projection. Lean 4.35.0.

Let (q) be the actual arity of a native sector, (P) its re-minimization, (w) an admitted prefix from its root and (wi) an admitted child. Let (B_w) be the limit of arithmetic means of the *input* rebased potential on increasingly deep cylinders below (w). If the two indicated means converge, the new Lean theorem `actual_projected_edge` gives the actual output drop (d(wi)), with (d(w)) the incoming drop to (w) and (d(\varnothing)=0):
$$
q,d(wi)=d(w)+(q-1)(B_w-B_{wi}).
$$
No arbitrary new projection or response rule is introduced. From supplied **rational triangular shell names** indexed by prefixes, `actual_edge_from_named_shells` computes every admitted projected drop in native rationals, and `actual_reflection_edge_from_named_shells` does the same for the primitive reflection when the input edge read is rational. These endpoints require explicitly named input data, but do **not** assume an equality to the projected boundary, convergence of input means or decay of the shell summands. The Lean proof derives each of these from the stated data and native ambient energy.

## Reuse and dependencies

- Actual sector geometry: `omegaRealSectorWords_succ_sum` and `omegaRealIncomingDrop_step` (G490), `omegaHaarRealLift_selectedKirchhoff` (G477), `omegaHaarStage_incoming_zero` (G530), `omegaSectorCylinderWeight_step` (G370), `omegaSectorCylinderWeight_decay` (G426), and `omegaNoteBranching_decay_le_eps` (G269). These give exact native shell algebra, not a numerically fitted kernel.
- The projection-to-input match uses `omegaHaarCompletion_sectorStage_trace` (G551), `omegaHaarStageTrace_residual_null` (G534), `omegaSelectedRealMeanSquareNull_local` (G402), `omegaSelectedRealNull_mean_converges` (G408), and the actual gauge-independent edge link G540. This bypasses any separate assumption that the entire range is a closed Haar basis.
- Energy and arithmetic: G407 means Jensen, G266 no duplicate level edges, G549 exact global energy bound, and G0j44 gauge transport. The previous sealed `RationalRecurrenceSummation` and `TriangularDescendantSummation` are pinned as exact source bytes in support.tsv; no previous candidate edited. G667/G668 handle finite rational input and finite support obstruction, not arbitrary structured tails. CL-231 assumes a different cutoff in a different star-turn budget. No new or overlapping CR was found; this is the missing native geometry of the existing child.

## Derivation and countercheck

At any admissible descendant (v), sum Kirchhoff over the exact enumerated layer. The sum of incoming drops on level (n+1) equals that on level (n), hence the incoming drop at (v). Independently of harmonicity, the difference between adjacent cylinder means is the average of incoming drops at the later level: the earlier level appears exactly (q) times in the sum of parent potentials. Thus for a harmonic potential (h) and prefix (w),
$$
(q-1)(h(w)-\operatorname{mean}_n(h,w))=(1-q^{-n})d(w).
$$
The limit gives (d(w)=(q-1)(h(w)-B_w)). For an actual sector output, the rebased input minus the output has zero limiting mean-square on the original sector **and on every fixed descendant cylinder**, so the input mean limit really is (B_w) for the output as well. Apply the last identity to (w) and (wi) and use the exact sign convention (d(wi)=h(w)-h(wi)) to obtain the displayed recursion. The entering edge of the sector root is zero in the actual stage, rather than a supplied boundary condition.

For the exact input mean, let (a_n) be the normalized sum of incoming drops at depth (n+1) below the chosen prefix. There is no harmonicity assumption here. Finite Jensen and the native level-edge enumeration show
$$
a_n^2\le q^{-(n+1)}\sum_{e\text{ at level }n+1}\!|\mathrm{drop}(e)|^2
       \le q^{-(n+1)} E_{mathrm{input}}.
$$
This gives native convergence (a_n\to0) by the existing dyadic estimates, not an assumed spectral gap. Adjacent means telescope as (operatorname{mean}_n U=U(w)-\sum_{j<n}a_j). A `ShellName` packages the rational value (U(w)), rational triangular sequences representing the actual (a_n), and nonunit gain checks. The already checked rational-series theorem computes the full sum; no limit of arbitrary pointwise rational coordinates is called rational. The exact rational boundary value is (U(w)-\sum_j a_j) and supplies the actual recursion.

The Python control independently builds finite-cylinder boundary data and harmonic potentials by the affine value recursion. It checks signed edge recurrences, shell conservation, exact finite-mean residuals and telescoping for nonharmonic input at multiple roots and widths. The controls check formulas, not the Lean kernel or preservation of all rational names.

## Primary sources

The repository's actual G370, G402, G408, G477, G490, G530, G534, G540, G549 and G551 definitions and theorems are primary for Ω. The rational-series background is the elementary weighted linear representation used in the previous sealed report (Berstel and Reutenauer, *Noncommutative Rational Series with Applications*, Chapter I §5, [author chapter](https://www.cambridge.org/core/books/abs/noncommutative-rational-series-with-applications/rational-series/6748A4A10E79198A13F5F042430D3C5D)). No external boundary formula is imported: the kernel proof here starts with the native Kirchhoff and trace statements.

## Implementation and build evidence

Three new native modules: `SectorBoundaryCurrent.lean`, `SectorProjectedBoundary.lean`, `SectorRationalShellBinding.lean`. Compile the two pinned support modules in support.tsv order, then these three in order, prefixing the temporary olean directory to the project LEAN_PATH. See build.log and the all-candidate-constants axioms.log. Numerical controls are in boundary_control.py. No assumption of an independent review or production integration.

## Result and remaining obligations

Partial. The complete **actual per-cut geometry-to-rational-mean bridge** is checked, including convergence, the signed output and the reflection read. The remaining theorem is the **uniform construction and preservation of the finite-alphabet rational profile**: build all input `ShellName` witnesses from the seed and prove that the output drop registers, after the next re-root and alphabet mask, again supply such names for every prefix. The new edge recursion gives the precise update to use; neither existence of all successive names nor the all-word invariant is asserted by these Lean files. Analytical exact impossibility remains distinct from approximate primitive synthesis, which is not excluded by rationality. Both gaps already belong to this CR; do not duplicate them.

## Integration and paper placement

Paper H, local/global section linking the native trace to the order-supplement successor obstruction. Present the signed boundary-mean law as an actual response-projection identity, not a new dynamical assumption or physical time law. Retain the named-input precondition in any paper use before the finite-state closure theorem is integrated.

Final isolated replay exit 0: 649 targeted dependency jobs; three module builds and kernel replays, zero warnings. All 132 candidate constants (including private and generated auxiliaries) use only propext and Quot.sound or subsets. All 3013 exact controls passed, including 947 nonzero edge checks.
