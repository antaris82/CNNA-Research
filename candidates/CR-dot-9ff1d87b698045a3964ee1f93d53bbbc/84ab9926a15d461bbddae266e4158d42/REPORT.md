# Successor transport: a rational square-class obstruction

## Statement and scope

CR-dot-9ff1d87b698045a3964ee1f93d53bbbc (nonblocking child of CL-213), renewed claim 84ab9926a15d461bbddae266e4158d42. BASE 7253180715cdb53ca23f7b6bde60e9c6faccd290; isolated run on its reservation child abdfe53756c9221814b81d1e0df186d63871424d; Lean 4.35.0. All state equations refer to the same named Ω carrier, the same base node and inherited child, the old signed unit detail, and the fresh coordinate selected by SuccessorSupport. No externally inserted phase, interpolation operator, or new primitive is used.

**Analytical result:** for every nonsquare integer starting arity (p), no finite word of the actual sector reflections, even at arbitrary roots and widths, maps the entire ordered adjacent plane to its successor by the prescribed `ffFoilAdjacentTransport`. In fact it cannot match the transport on the signed detail input alone. The most elementary instance is (2\to3), where the square class changes by (14). In the native Lean candidate the implication from a rational raw fresh-coordinate read to the exact impossibility is kernel-checked, including the full (2\to3) nonsquare arithmetic. The rational finite-state invariance under the actual projection is proved analytically below, not yet in Lean. No positive gap for unrestricted approximate or infinite-word synthesis is proved.

## Reuse and dependencies

The pinned `SuccessorSupport.lean` supplies `selectedEdge`, `liftChild`, `freshRead` and `detail_read`. `ff_foil_adjacent_transport_chart` identifies the same old signed detail and prescribed target. `ff_foil_adjacent_normalizes` and `p3cy_adjacent_lambda_exact` give the genuine square of the chart normalizer, not a rescaled comparison chart. G551 identifies the sector output with a balanced harmonic stage with the original trace; G534 gives `omegaHaarStageTrace_residual_null`, G477 gives selected-node Kirchhoff, and G556 gives zero gradient away from the admitted edges, including the entering edge. The rational seed is `r249Eta p b [c]`, equal to `r249Eval p b [] c` after simplifying the zero term, whose `r228BlockPot` uses the actual rational depth-one cylinder from G441. `LocalStar.FiveNonSquare` supplies native integer parity and denominator witnesses. No production module or existing audit was changed.

The earlier same-task candidate 815cb399 estimates the number of wide cuts but allows enough widening; this square-class obstruction does not have a width or word-length bound. CL-231 estimates composite star turns on a fixed edge. The CL-104 finite-orientation obstruction concerns a different specified outlet operator. No closure of the separate conditional clock comparison CL-213 is asserted.

## Derivation and countercheck

### 1. Analytic invariant of the actual sector projection

Use a finite word, append the two chart anchors and the addressed edge, and take a finite common ancestor chart for these roots. Equivalently, if working in a disjoint tree component, ignore all cuts there because their projected gradients have disjoint support. The finite ancestry paths and all widths have a finite common alphabet bound (L). The address (w) is ordered from ancestor to descendant; in the Lean word API translate by its selected-node map. All gradients under consideration vanish on and below exits from this (L)-alphabet cone, apart from the finite ancestry paths which were included in it. The potentials are up to a common additive constant. A finite path-prefix gate, and freezing the current value at an excluded edge, are both finite-state operations.

A rational-state potential on that finite alphabet is one of the form (f(w)=uM_wv), where (u,v,M_i) have rational entries, (M_\varnothing=I) and (M_{wi}=M_wM_i). It may have infinitely many nonzero edges. Direct sums preserve addition and rational scaling. Prefix restriction multiplies the initial row by a finite product; the inverse operation, extension by a constant outside the prefixed cone, uses a finite chain tracking that prefix and one constant state (subtract the constant before gating, then add it back).

To project such a finite-energy potential onto the actual (m)-child sector at some root (a), let
$$
b_f(w)=\lim_{n\to\infty} m^{-n}\sum_{|v|=n,\ v\in[m]^n} f(awv)
=\lim_{n\to\infty} uM_aM_w A^n v_0,\qquad A=m^{-1}\sum_{i<m}M_i,
$$
where (v_0) is the original output column. Each mean limit exists: the change in mean between successive levels is bounded by the square root of the total energy on that level divided by the square root of the number of edges. Summing the resulting geometric upper bound using the global energy suffices. Subtracting (f(a)) to use the native rebased trace just subtracts a rational constant.

For a fixed rational row `r` with convergent (s_n=rA^n v_0), its generating function (s(z)=r(I-zA)^{-1}v_0) is rational over ℚ by the adjugate formula; it equals the converging scalar power series on (0\le z<1), first near zero and then by the power-series recurrence. The bounded sequence and convergence imply ((1-z)s(z)\to\lim s_n): split the weighted sum into a finite prefix (vanishes) and a tail within any chosen error of the limit. A rational function with finite limit at the rational point (1) has rational limit, by canceling powers of (z-1). This is not a generally invalid passage of rationality through limits. Take a finite rational basis of the row span of ({uM_a M_w: w\in[m]^*}). Each basis-row limit is rational; linearity and a rational linear system give a single rational column (t) with (b_f(w)=uM_aM_wt) for every (w) in the sector.

For the actual balanced harmonic output (h) of G551, the trace-null estimate of G534 implies that its cylinder means are exactly (b_f(w)); an individual fixed prefix has probability (m^{-|w|}), so the total mean-square error bound implies convergence even restricted to that prefix. Interpreting (h) with the same gauge as that trace, use the actual Kirchhoff law at children (G477). If (H_n) is the average of (h) at depth (n) below a node (wi), then for (n\ge1),
(H_{n+1}-H_n=(H_n-H_{n-1})/m) by averaging Kirchhoff; also (H_1-H_0=(h(wi)-h(w))/m). The entering edge of the sector root has zero drop (G556), so its first mean increment is zero. Summing these geometric identities gives
$$
 h(\varnothing)=b_f(\varnothing),\qquad
 h(wi)=m^{-1}h(w)+(1-m^{-1})b_f(wi).
$$
A gauge change between the native pinned output and this (h) changes no drops. These formulas are consequences of the actual native trace plus harmonicity, not a new operator chosen to have rational coefficients.

The bottom equation can be implemented by adjoining (h(w)) to the row (uM_aM_w); the update at (i) is a rational block matrix. Off the admitted alphabet, G556 makes the potential constant after exit. An absorbing register stores (h(w)) when an excluded label is seen, and holds it thereafter. Adding the finite prefix gate gives a rational-state representative of the projection's gradient on the full finite common chart. Thus (P_a) preserves the finite-energy rational-state class and so does (2P_a-I). This derivation does not assume that a general real limit of rational gradients is rational.

The seed (r249Eta\) has an eventually constant rational boundary cylinder. Its own mean values are a finite-state function that remembers the first child, and the same harmonic recursion gives its rational-state potential. Hence the unnormalized detail (K_bw_b=(P_bP_d-P_dP_b)w_b) and every finite primitive word applied to it are in the class. In particular every such word's raw fresh-edge coordinate is rational.

As a necessary negative control, rational **pointwise coordinates alone** would not suffice. Choose rational depth averages (a_n\to\sqrt 2) in one binary branch with (|a_n-\sqrt 2|\le4^{-n}), and identically zero in the other branch. All drops are rational, and the energy tail is bounded by a constant times (sum_n 2^n 16^{-n}). In the balanced harmonic projection the boundary values are (\sqrt2,0); the root and selected child potentials yield an irrational edge drop of magnitude (\sqrt2/4). The finite-state hypothesis is essential.

### 2. Native reduction and square arithmetic

Write (g_p=\lambda_p(1-\lambda_p)=(p-1)(p^3-p+1)/p^6), (N_p^2g_p=1), (\lambda_p=(p-1)/p^3). A matching word has to send (N_pK_bw_b) to (N_{p+1}K_{b+1}w_{b+1}). Scalar commutation with primitive words and the actual fresh read give (N_p r=N_{p+1}a) at that edge, where (r\in\mathbb Q) is the raw word read and (a=-\mathrm{ffExtraScale}(b+1,b+2)\ne0). Squaring and using the normalizer gives (r^2 g_{p+1}=a^2 g_p). Thus (g_p/g_{p+1}) would be a rational square.

For a nonsquare integer starting arity \(p\), choose a prime \(\ell\mid p\) whose exponent \(e=v_\ell(p)\) is odd. The valuation of \(g_p\) is \(-6e\); its two numerator factors are \(-1\) and \(1\) modulo \(\ell\). The valuation of \(g_{p+1}\) is \(e\) since the first numerator factor is \(p\), and the other numerator factor and denominator are \(1\) modulo \(\ell\). The ratio has valuation \(-7e\), which is odd. Thus exact matches fail at every nonsquare starting arity, not merely prime starts. This test makes no claim for perfect-square starting arities.

For (p=2), (g_2=7/64), (g_3=50/729), and multiplying the ratio by ((80/27)^2) gives (14). The Lean calculation uses (g_2=7(1/8)^2), (g_3=2(5/27)^2), factoring their cubes rather than evaluating large quotients. The native integer argument in `TwoModuloFour` proves that no rational square equals a tree integer (4k+2): clearing denominators yields an integer equation; an odd numerator is impossible by parity, an even numerator with odd denominator contradicts parity after canceling a factor of two, and an even denominator permits strict descent in its native path count. The binary endpoint is conditional on the raw-read invariant only, not a hypothesis of nonsquareness.

The exact Python control implements rational weighted rows, the geometric harmonic recursion, and a rational projection onto the generalized (1)-eigenspace for computing the mean functional (Fitting decomposition for the fixed finite matrix). It checks admitted Kirchhoff, omitted edges including after exit, the native-sign target raw read (-1/6) in (2\to3), and three distinct rational reads in ten fixed words. The 4,929 nonsquare-arity checks are corroboration, not the general valuation proof. These models are controls of the analytical formulas, not independent Lean verifications of the invariant.

## Primary sources

CNNA native source declarations and G477/G534/G551/G556 are the primary technical sources for the Ω mechanism. M.-P. Schützenberger, “On the definition of a family of automata,” *Information and Control* **4** (1961), 245–270, [DOI](https://doi.org/10.1016/S0019-9958(61)80020-X), [original reprint](https://igm.univ-mlv.fr/~berstel/Mps/Travaux/A/1961-4DefinitionFamilyAutInfCtl.pdf). The linear-representation terminology follows Berstel and Reutenauer, *Noncommutative Rational Series with Applications*, Chapter I §5, [author chapter](https://www.cambridge.org/core/books/abs/noncommutative-rational-series-with-applications/rational-series/6748A4A10E79198A13F5F042430D3C5D). Their general recognizability theorem is not needed here: the row update is given directly. Neither source identifies Ω's projection nor supplies the successor obstruction.

## Implementation and build evidence

Three new native modules: `SuccessorRationalReduction.lean` (scale and arbitrary-word square reduction), `TwoModuloFour.lean` (constructive rational nonsquare), `BinarySuccessorObstruction.lean` (actual binary-to-ternary defect and conditional no-word theorem). All support is bound in `support.tsv`. See build.log and axioms.log for replay. A rejected dry run tried to reduce the concrete rational constants with an expensive decision procedure; exit 137. The successful implementation uses polynomial certificates and small symbolic cancellations instead.

## Result and remaining obligations

The exact finite-word alternative is ruled out analytically at all nonsquare starts, including (2\to3). The Lean status remains partial because neither the finite-state mean preservation theorem on the actual unbounded Ω cone nor the general valuation corollary has been machine-checked. The fully native conditional binary obstruction can be reviewed now without assuming the analytical conclusion. Approximation remains open: rational multiples of a fixed nonzero scale are dense on a coordinate, so this exact invariant alone gives no positive error floor for sufficiently long unrestricted words, let alone vanishing accumulated error. The previously checked wide-cut budget remains the applicable quantitative necessary condition. Both outstanding directions already belong to this same CR; no redundant obligation is opened.

## Integration and paper placement

Paper H, ORDER/TRANSPORT after the growing wide-cut bound, with independent review before integration. Distinguish the actual harmonic stage from a generic arbitrary projection and the analytical exact result from the conditional Lean endpoint. No change to source registry or proposed evolution mechanism, and no implication for a physical clock, metric, or outcome law.

Final isolated replay exit 0: 1125 targeted dependency jobs, three new modules built and replayed; zero warnings. All 116 candidate constants, including private and generated auxiliaries, have only propext and Quot.sound or subsets. Final exact controls: 353 recurrence/support checks, ten primitive-word fixtures and 4929 nonsquare starting arities.
