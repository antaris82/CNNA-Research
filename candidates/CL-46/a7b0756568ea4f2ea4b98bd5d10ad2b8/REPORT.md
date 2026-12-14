## Statement and scope

CL-46 (P50), reserved at source commit d15c25567c8d1048aa0b594e31195eebb72f1af5, Lean 4.35.0. For every actual Omega anchor and unrestricted native packet coefficients, perturb the two *rescaled signed* readouts by additive errors in the native interval [-eps,eps], eps >= 0. The native inverse decoder guarantees that both coefficient errors lie in [-eps/18,eps/18]. Every decoder from two reported values to two coefficients that guarantees a common radius r has r >= eps/18. The real comparison separately certifies the induced infinity norm of the inverse and the extremal Euclidean gains (hence the spectral condition number).

## Reuse and dependencies

The existing Phase3_0154.ExteriorTwoLetterEntry defines ffEnterPacket, ffLeftEntryRead, ffRightEntryRead and ffDecodeEntry. Its ff_two_entry_reads proves the actual output pair is (19a+b,19b+a), and ff_two_entry_decode proves the exact inverse on clean output. The candidate binds to both theorems; it does not rederive a geometry result or posit an arbitrary matrix. CONTROL_REVIEW.md contains the prior analytical calculation, not kernel theorems for the bounded-noise problem. Searches for the actual readout FQNs and the numerical condition found no prior certified noisy counterpart. The native proof uses TreeR's order and the actual embedded rational constants. The comparison uses CNNAComparison.realValue from Bridge.RealEvaluation; it adds no imports to native code.

## Derivation and countercheck

The inverse row is (19u-v)/360. Factor 360=(19-1)(19+1) and apply interval monotonicity twice to get its gain 1/18; row_sharp attains it at (eps,-eps). Linearity and the clean decoder identity transfer the bound to actual packets. Opposite native inputs +/- (eps/18,-eps/18) produce opposite exact read pairs +/- (eps,-eps). Admissible errors make both reports (0,0). The first output coordinate of any decoder must lie in both error intervals, forcing r >= eps/18. The endpoint eps=0 is included. This is a deterministic guarantee, not a stochastic or average-case assertion.

For the comparison, writing S=x²+y² and E=(19x+y)²+(19y+x)² gives E-324S=38(x+y)² and 400S-E=38(x-y)². Nonzero witnesses (1,-1) and (1,1) show both bounds are exact; the squared gains are 324 and 400, giving condition number 20/18=10/9. The evaluated read theorem ties the matrix to the same actual readout; the inverse formula, infinity gain bound and signed witness certify the induced inverse infinity norm.

## Primary sources

Nicholas J. Higham and Desmond J. Higham, “Backward Error and Condition of Structured Linear Systems,” SIAM J. Matrix Anal. Appl. 13 (1992), 162–175, [DOI 10.1137/0613014](https://doi.org/10.1137/0613014). Checked the publisher abstract: its structured perturbations concern matrix parameters and backward error, whereas CL-46 keeps the matrix fixed and changes calibrated data only. For the subordinate norm and condition convention see Nicholas J. Higham, Accuracy and Stability of Numerical Algorithms, 2nd ed. (2002), Chapter 7, [DOI 10.1137/1.9780898718027.ch7](https://doi.org/10.1137/1.9780898718027.ch7). No novelty claimed; the native upper and lower bounds do not depend on either reference.

## Implementation and build evidence

TwoEntryNoise.lean is the native interval, decoder and indistinguishability proof. TwoEntrySpectrum.lean is the isolated real comparison. See build.log and the raw endpoint audit in axioms.log. Early attempts preceded dependency completion and reported the missing ExteriorTwoLetterEntry olean; subsequent drafts exposed rewrite-direction and overly broad rewrite errors and a misapplied absolute-value lemma. Final runs use the registered dependency build and check both corrected source files separately.

## Result and remaining obligations

Candidate solves the stated calibrated problem. No claim for noise before rescaling, inputs constrained to normalized states, other cut words, or detector statistics; none is a prerequisite of CL-46. No new required child obligation was found.

## Integration and paper placement

Register the native module after ExteriorTwoLetterEntry and put the comparison only in the pinned Mathlib bridge. Update P50 with separate native and comparison endpoints and these limits after independent review and host verification. This is a mathematical robustness bound, not a detector law.
