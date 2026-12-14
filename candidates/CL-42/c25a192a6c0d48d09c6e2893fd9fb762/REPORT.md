## Statement and scope

CL-42 / P45, native Lean 4.35.0. Claim c25a192a6c0d48d09c6e2893fd9fb762; base 5be39e329a5aeb7116d94c86d29690e078592f30. Write \(E_n=\texttt{omegaRealEnergyOn}\ U\ (\texttt{omegaEdgeExhaustion}\ n)\). From \(\texttt{OmegaRealBoundedEnergy}\ U\) we prove \(\neg\texttt{r34EnergyCounterprecision}\ U\) without LPO, Unique Binary Choice or Markov's principle. The supplied certificate is
$$
\exists k\ \forall i\ \exists n\ \neg(E_n\le E_i+2^{-k}).
$$
This does not extract a certificate from the negation of tail tightness, and does not infer a global tail modulus.

For any supplied horizon \(H\) and start \(s\), recursively let \(i_0=s\), \(i_{j+1}=\max(i_j,H(i_j))\). If the exhaustion energy is bounded by \(E_s+B\) for any supplied natural \(B\), Lean proves that there is \(j<2^{k+1}(B+1)\) with pairwise variation strictly smaller than \(2^{-k}\) throughout \([i_j,i_{j+1}]\). The same proof accepts a tighter supplied iteration count \(J\) whenever \(M<E_s+2^{-k-1}J\). From a real bound alone an integer envelope exists by the native Archimedean property; only the envelope-supplied theorem exposes a computable budget expression. These are counts of horizon iterations, not a global index bound independent of \(H\).

## Reuse and dependencies

- G759: exact `r34EnergyCounterprecision` and the prior LPO/UBC-dependent bounded exclusion. G757/G758: extraction from failure of tail tightness remains separate. G745/G744: constructive exhaustion and maintained logical boundaries. G509 and G336 supply monotonicity and duplicate-free exhaustion; G0j39 supplies the bound on finite edge sets.
- `TreeAnalysis.RealOrderApartness`: constructive `TreeR.lt_cotrans` and `TreeR.archimedean`. `TreeAnalysis.PathMax`: canonical max and its two lower bounds. `natCast_twoPow_mul_eps` computes the budget factor. Keyword and catalogue search found only G759's earlier exclusion, not the strengthened premise-free endpoint or the finite envelope bound on this carrier.

## Derivation and countercheck

Set \(\delta=2^{-k-1}\). Locatedness compares the supplied \(E_n\) against the separated endpoints \(E_i+\delta<E_i+2^{-k}\). The lower alternative \(E_n<E_i+2^{-k}\) contradicts the supplied negated non-strict comparison. Thus each supplied failure gives a strict gain \(>\delta\). Finite induction in Prop produces one index above \(E_s+j\delta\) for any \(j\); no infinite choice sequence is assembled. Apply Archimedean comparison to \((M-E_s)/\delta\) to exceed the real bound. This part does not even need monotonicity.

For the maximal horizon sequence, located comparison at each step gives either a small jump \(E_{i_{j+1}}<E_{i_j}+2^{-k}\) or a gain \(>\delta\). The latter case throughout the first \(J\) steps forces \(E_{i_J}\ge E_s+J\delta\). That contradicts the budget premise. Native monotonicity bounds all pairs in the successful interval, in either order. The integer expression substitutes \(J=2^{k+1}(B+1)\), so the lower ledger would be exactly \(E_s+B+1\). Lean proves the finite existential in Prop, not a new function that selects witnesses from arbitrary real quotient classes.

The separate rational checker sweeps finitely supported nondecreasing profiles against multiple horizon maps, including \(H(i)<i\). A delayed unit jump defeats every proposed uniform global cutoff based only on budget and precision; this is a check on the logical interpretation, not a counterexample to the finite-window theorem.

## Primary sources

Hannes Diener, *Constructive Reverse Mathematics*, [Habilitationsschrift](https://dspace.ub.uni-siegen.de/bitstream/ubsi/1306/1/Habilitationsschrift_Hannes_Diener.pdf), §1.2.2, pp. 15–16, [arXiv:1804.05495](https://arxiv.org/abs/1804.05495). Checked the monotone bounded metastability argument and the separation from convergence principles. Its finite-growth mechanism is the same; the Lean candidate supplies explicit cut-index/horizon witnesses in the native \( \Omega \) exhaustion and a distinct exclusion for the supplied G759 certificate. No novelty is claimed for the abstract monotone metastability argument.

## Implementation and build evidence

- `ConstructiveWindow.lean`: half-precision gain, finite Prop induction, Archimedean cut, located finite-window comparison, and explicit rational/integer budget lemmas.
- `ExhaustionMetastability.lean`: `cl42_bounded_energy_no_counterprecision`, `cl42_energy_window_integer_budget` and `cl42_bounded_energy_has_window` use the actual Omega exhaustion.
- `build.log` records the pinned toolchain and exact SHA-256 for both source files; the registered G759 target built with 617 jobs. Both files were compiled byte-for-byte in an isolated temporary directory using `lake env lean -R <scratch> -o <scratch>/<module>.olean <scratch>/<module>.lean`, exit 0. Early drafts corrected imports and local rewriting; no errors or warnings from final candidates. A separate axiom probe of all 25 public declarations found only `propext` and `Quot.sound`. `countercheck.log` records 14,708 exact finite Python tests. No full build or integration.

## Result and remaining obligations

Solved as isolated native code for the stated target. No new required child. G757/G758 already track the different extraction question, for which the existing logical premises are unchanged. No physical metastability, evolution timescale or global Cauchy modulus is established here. Next: independent review and integration.

## Integration and paper placement

Standalone candidate; do not replace the G759 extraction theorem. Present the weaker-hypothesis exclusion alongside its older proof and the finite budget beside it, with the supplied certificate and horizon explicitly quantified. No production imports, catalogue, or workflow changed.
