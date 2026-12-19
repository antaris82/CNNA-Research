# Native rational stock and exact triangular descendant summation

## Statement and scope

CR-dot-9ff1d87b698045a3964ee1f93d53bbbc, nonblocking successor execution child of CL-213. Claim 8d5d1eedd9884b1caedd1fa493fc7b2b; BASE c2c09d1740e459de561ba5b2e11fe8463feb5ba8; isolated reservation child 0dff82e8b42f4b6f363d1536580fbac5d0ac3453. Lean 4.35.0, native `QStar`, `TreeR QStar`, `TreeN` and lists.

The new general scalar theorem `exact_embedded_sum` gives an explicit rational value for an infinite series once the summand tends to zero and a finite list of difference operators Δ_q f(n) = f(n+1) − q f(n) annihilates it with every gain q different from 1. The proof also establishes existence of the partial-sum limit (it need not be supplied). The native `triangular_series_converges` derives the annihilation premise for every linear combination of a finite triangular family, allowing repeated gains and signed read weights. No matrix diagonalization, distinct eigenvalue assumption, general rationality of limits, real division, or choice. No assertion here that an arbitrary sequence of primitive Ω projections has already been encoded by such a triangular family in Lean.

On the actual named Ω energy carrier, the new exact stock bridge gives a rational witness at **every edge** after one genuine cut or reflection applied to finite-support rational input. It also checks that the output of a nonzero cut is not finitely supported, and the same is true of its reflection of that input even if the reflection is tested against an arbitrary new finite cover. That finite-support bridge cannot be iterated.

## Reuse and dependencies

- Arithmetic: `TreeNumbers.PathRationalField` source in `Foundation/PathRationals/TreeNumbers/PathRationalField.lean`, native `inv_mul_cancel'`, `TreeR.ofQ_add`, `ofQ_mul`, `ofQ_injective`, and `LocalStar.PolyIdentity` for small exact polynomial identities. `Foundation.ListSums` supplies `LocalStar.sumL`. Checked `p3az_geometric_elimination` (Phase3_0050): it eliminates a sum of homogeneous modes with **distinct** gains; it does not sum triangular mixtures or handle repeated-gain feeding. Existing `b23aj14_triangular_solve` is a fixed three-scalar solve, not the general recurrence theorem.
- Limits: `TreeR.ConvergesTo`, `TreeR.limit_unique`, `converges_add`, `converges_mul`, `converges_neg`, `omegaRealConverges_constant`. G506, G0j58 and G0j59 give exact rational approximants, chart data and controlled convergence, not exact rationality of the limiting coordinate. G287/G288 already construct an irrational √5 energy limit out of rational stages.
- Actual single cut: G591's `r163FiniteRationalCompletion_drop`, G543's `omegaHaarFiniteRationalCode`, G667's `r178FiniteSector_stage`, `r228_finite_potential`, and G540/G0j39 transport to the actual edge coordinate. G668's `r178Sector_finite_output_zero` and `r178Sector_finite_reflection_noninvariant` exclude the finite-support induction. For the unbounded follow-up: G537's `omegaHaarAnchorLE_common` encloses finitely many cuts in one finite-alphabet ancestor chart; `r228_blockLift` and `p3az_pure_edge_closed` give actual rational depth profiles; G551/G534/G477/G556 provide exact trace, Kirchhoff and omitted-edge laws used in the preceding analytical report. The finite rational proof is independent of the latter unresolved carrier induction.
- No equivalent general native exact summation theorem was found in the named stock, or in the adjacent CL-213, CL-218 or CL-231 drafts. The earlier square-class report is unchanged. No production imports, audit registry or catalogue source rows modified.

## Derivation and countercheck

For s_N(f) the sum at indices 0 through N−1, Lean checks the finite telescope
$$
s_N(\Delta_q f)=(1-q)s_N(f)+f(N)-f(0).
$$
The limit operations turn a known sum S(f) into S(Δ_q f) = (1−q)S(f)−f(0). Process the finite filter list from the end: when the sequence is identically zero the value is zero; each preceding step undoes exactly one filter by rational division by 1−q. The theorem proves equality to this computable rational value even when a supplied limit is expressed on the real completion. Conversely, Lean proves convergence without assuming a limit: solve the finite telescope for s_N(f) at each step and use the already constructed filtered sum and f(N) → 0.

The triangular record requires that filtering the head lane by its own gain yields a rational linear combination of the following lanes. The differences commute and are linear, so the subsequent filters kill the head's remainder and all lower lanes. No distinctness needed. The repeated-gain Lean control is the actual rational sequence f(n)=(n+1)2^(-n): one half-gain difference is nonzero and two annihilate; the rational summation certificate is 4. The Python controls compare 480 rational triangular systems against an independent backsolve of (I−M)y=v, reject a singular gain and a false recurrence, and corroborate the general square-class argument at 4096 arities. Finite tests are not the theorem.

**Route to the actual Ω projector (analytical, not yet implemented).** Use edge drops, not vertex potentials, to avoid a constant eigenvalue 1. In one common finite alphabet encode the nonempty edge-address read as u M_w v with simultaneous triangular letter matrices whose diagonal entries are of magnitude strictly below one (seed: an amplitude on the first label, then geometric decay ≤1/2 or zero). A finite prefix gate uses nilpotent flag transitions; a forbidden letter stops the drop contribution. Re-rooting is a finite initial row update. In an m-branch sector, let
$$
F_i(w)=\sum_{n\ge0}m^{-n}\sum_{|t|=n}x(wit).
$$
Each summand is a triangular read with transition the rational average of the letter matrices. Cauchy–Schwarz bounds the n-th descendant average by the square root of the total energy times m^(−n/2). The theorem above evaluates these exact infinite sums with rational coefficients; dependence on the row uM_w is linear. Subtract the average of the F_i across the m branches to center the local contrasts. The actual harmonic output recurrence from G551/G534/G477/G556 in the preceding analytical argument is
$$
d(wi)=m^{-1}d(w)+(1-m^{-1})[F_i(w)-m^{-1}\sum_{j<m}F_j(w)],
$$
with entering drop d(root)=0 and zero drops away from the sector. Append the single rational drop register to the triangular row; its diagonal is 1/m inside the sector and zero on exit. Direct sums give rational scaling and 2P−I. This would give closed triangular representatives at each actual primitive step. In the native candidate only the independent exact summation and finite-cut endpoints are checked; the weighted address encoding, trace-to-prefix mean equality on every actual subtree and recurrence identification are still to be implemented.

**All-arity analytical square-class strengthening.** Let g_p=(p−1)(p³−p+1)/p⁶, C=p³−p+1 and D=(p+1)³−(p+1)+1. The square class of g_p/g_(p+1) is p(p−1)CD. The factor p is coprime to the others; C is also coprime to the others since D−C=3p(p+1), C is 1 modulo each of 3,p,p+1,p−1. If the product were square, both p and C would be square. For p=a²≥4, (a³−1)² < a⁶−a²+1 < (a³)², contradiction. Thus the analytical obstruction applies even at perfect-square starts. This stronger arithmetic is not claimed kernel-checked for general p, and leaves approximate synthesis open.

## Primary sources

CNNA native source declarations listed above are the primary sources for the actual operators and constructive arithmetic. Weighted linear representations are used in the elementary sense of Berstel and Reutenauer, *Noncommutative Rational Series with Applications*, Chapter I §5, [author chapter](https://www.cambridge.org/core/books/abs/noncommutative-rational-series-with-applications/rational-series/6748A4A10E79198A13F5F042430D3C5D), checked in the predecessor run. The native proof here uses elementary telescoping and limit uniqueness, not an external rational-series theorem, Abel limit or the invertibility of a classical matrix resolvent.

## Implementation and build evidence

Four isolated native modules: RationalRecurrenceSummation, TriangularDescendantSummation, RepeatedGainControl, RationalFiniteCutStock. Targeted pinned build and separate kernel replay; see build.log and all-candidate-constants axioms.log. Numerical controls use Python exact fractions. No independent review, integration or full-host build claimed.

## Result and remaining obligations

Partial. Generic exact summation is now kernel-checked, together with the actual one-cut/one-reflection stock bridge and a no-finite-cover negative result. Remaining formal obligation in this same CR: construct the triangular representation of every relevant unnormalized Ω profile, match its descendant-mean update to the **actual** G551 projection at arbitrary roots and widths, and feed the invariant to the existing square-class endpoint. The analytical obstruction is all-arity, but no approximation error floor independent of the budget is shown, and no new duplicate CR is needed.

## Integration and paper placement

Paper H, local/global and the order supplement after exact successor obstruction. Reuse the scalar summation as a common arithmetic lemma rather than duplicating it per cut. Keep the finite-support lower bound distinct from the invariant on infinite structured tails. Neither a native physical clock nor a dynamical phase selection follows.

Final isolated replay exit 0: 810 targeted dependency jobs; four module builds and kernel replays, zero warnings. All 115 candidate constants (including private and generated auxiliaries) use only propext and Quot.sound or subsets. All exact controls passed.
