## Statement and scope

CL-101 / EW-RG3. On the native real comparison ledger, let x be markovReal QStar p for an arbitrary Boolean stream p, where x is zero if there is no hit and 2^(-j) at first hit j. Use A=diag(1,x) and G=diag(1,1-x). Lean proves x in [0,1], A with one-dimensional image exactly when x=0, injectivity when a positive second diagonal is supplied, equality of eigenvalues of G exactly at x=0, and the ordered gap x. The uniform rank-one-or-positive-second-eigenvalue and tie-or-positive-gap alternatives are each equivalent to LPO. Rank-one-or-not (or tie-or-not) is separately equivalent to WLPO. The theorem concerns the explicitly diagonal two-coordinate map, not arbitrary spectrum or an eigenvalue algorithm.

The actual CNNA zero-tick foil read realizes the separate energy tap y=x², not y=x. The same rank-one and strict-gap predicates hold for the y-ledgers; a direct finite certificate can also be extracted from a rational lower bound on that actual energy. Neither ledger is asserted to be the operator of a simultaneous two-register evolution.

## Reuse and dependencies

Exact base a4c8de52bf2b0dd25e6b19ab490b34c6300f6500. Only import Phase3_0200.FoilDecisionTransfer, which transitively supplies the native first-hit modulus, Phase3_0198.GenesisDRPRecordLogic and the R249 foil chart. Reuse ff_logic_delayed_prefix, ff_logic_delayed_exact, ff_foil_energy_tap_zero, ff_foil_tap_zero_eq_zero and ff_foil_tap_zero_positive. Search checked the CL-101 RG-PH-CLOSURE and JOINT-LIMIT-LOGIC report/draft, native Markov helpers and existing tap comparisons. Those drafts already establish prospective scalar logical predicates and delayed hits; this candidate formalizes the originally requested two diagonal maps and the finite quantitative recovery of the first hit and exact value from a supplied lower bound. No claim that general LPO calibration is novel.

## Derivation and countercheck

The fixed first column is (1,0). Vanishing of the image's second component is equivalent to x=0 by testing (0,1). A positive x makes multiplication by x cancellative, which gives injectivity. On G the difference of the declared eigenvalues is x, and the first eigenvalue is at least the second by nonnegativity. The native first-hit stream is zero exactly for an all-false sequence; strict positivity supplies a hit in Prop. Hence universal positive decision gives LPO, while zero versus its negation gives only WLPO. Neither principle is assumed anywhere in the candidate.

For each fixed prefix n there are two indistinguishable rational inputs, no hit and a hit at n+1, with exact gap 0 and 2^(-(n+1)). This refutes a uniformly fixed finite prefix for both exact rank and exact gap decisions. Conversely if no hit occurred through n, every later term and the limit are at most 2^(-(n+1)). Given rational d>0 with d≤x, choose n with 2^(-(n+1))<d. Then findFirst p n is a certified true first hit and the exact gap is recovered. Strictness of this cutoff matters since the delayed-hit example attains the upper bound. For y=x² the corresponding cutoff is 2^(-2(n+1))<d with d≤y; the actual tap is then exactly 2^(-2j). The candidate does not assume a finite certificate for a zero or arbitrarily small gap.

## Primary sources

Douglas Bridges and Fred Richman, Varieties of Constructive Mathematics, Cambridge University Press (1987), §1 publisher excerpt, PDF p. 4, https://assets.cambridge.org/97805213/18020/excerpt/9780521318020_excerpt.pdf . The excerpt identifies LPO with deciding zero versus constructive difference of a real via a first nonzero binary term. This is the general logical precedent, not a proof of the specific native spectral mapping or the explicit cutoff. The weaker alternative is formalized directly using the repository's exact TreeR.WLPO definition.

## Implementation and build evidence

Spectral.lean is an isolated native module. Pinned Lean 4.35.0, registered target build completed 1098 jobs, isolated module exit 0. Twenty-five endpoint axiom probes use only propext and Quot.sound. See build.log, axioms.log and replay.txt. controls.py checks 32,829 rational cases (enumerated first-hit, prefix-tail, exact rank/gap and squared tap boundaries); these controls are not substituted for the kernel proof. Early draft errors were corrected before the final clean replay.

## Result and remaining obligations

Requested calibration is covered at the native diagonal comparison level and additionally bound to exact predicates of the actual zero-tick squared tap. No new child: literal autonomous generation of either diagonal ledger by physical or multi-register dynamics was not asserted and is outside this comparison. Independent review remains required.

## Integration and paper placement

Consider integrating as a named Paper E comparison module following FoilDecisionTransfer. Release can state the conditional quantitative certificate and logical equivalences, not event selection, spectral analysis of arbitrary response dynamics or any claim that a real detector computes LPO. Keep actual tap and the comparison ledger explicitly separate.
