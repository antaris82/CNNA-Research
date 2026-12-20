# The consecutive-Ω-arity square-class obstruction

## Statement and scope
Claim bf0bbe62255642d4a061adc9efec5960 for CR-dot-9ff1d87b698045a3964ee1f93d53bbbc, the existing CL-213 follow-up. Claim base 1d39d4b1baf12f9530e8fd0a4ef6e4b873efbeb9; isolated replay on published reservation 722043ebcf333fef55cb6112d194a92d09830afd, Lean 4.35.0. For every path arity n>1, write p=n, C=p³−p+1 and D=(p+1)³−(p+1)+1. No native rational value squares to p(p−1)CD. Equivalently for the stated rational weights gₚ=(p−1)C/p⁶, no rational x satisfies x²p⁷D=(p−1)C(p+1)⁶, the cross-multiplied square condition x²=gₚ/gₚ₊₁. The final theorem is stated in this exact cross-multiplied form. It assumes no result about representations of actual Ω words.

## Reuse and dependencies
Stock inspected: LocalStar.NormalFormCompatibility has least-denominator divisibility (nfDen_dvd), canonical coprimality (coprime_of_isNF) and exact signed division; RationalNormalForm has nf_eqv and nf_idem. It does not derive a signed unit combination for arbitrary native coprime path counts. The existing FiveNonSquare, ThreeSevenNonsquare and TwoModuloFour scalar arguments do not give this quantified consecutive-arity result. Reuse earlier immutable candidates ea6be37… (path_factor_separation_coprime) and 0ad003d… (square_arity_coefficient_no_integer_square) with their literal qualified imports, not duplicated proofs. All direct mathematical support inputs are pinned in support.tsv.

## Derivation and countercheck
Proof author Dot. The two reused proofs also list Dot. Bounded induction on the sum of two path counts turns their coprimality into a signed unit combination; subtraction preserves coprimality by addition of exact divisor witnesses. Squaring the unit combination excludes any nonunit reduced denominator when the squared fraction has denominator one. Separately, reduce a/r for a·b=r². Exact normal-form divisibility gives a=u·g and r=v·g with u,v coprime. Then g·v²=u·b; the squared unit combination of u and v proves u divides g. Write g=u·j; the formulas for a and b now show j is a common divisor, hence a=u² and b=v². Applying this twice to the two already checked coprime factors gives p=a² and C=b². The already checked strict square gap contradicts C=b², since a>1. A direct polynomial identity rescales the cleared ratio by the cube of p+1, proven nonzero, to the product square contradiction. Every polynomial equality used here is an explicit kernel certificate; no numerical sampling substitutes for these proofs.

## Primary sources
The original proposed application is the square-class calculation in the published 8d5d1eedd9884b1caedd1fa493fc7b2b report. The native definitions and exact denominator properties come from the cited RationalNormalForm and NormalFormCompatibility sources. The proof uses elementary exact identities and bounded induction, not an external factorization or square-root oracle.

## Implementation and build evidence
Run bash replay.txt with Lean/Lake 4.35.0 from the repository. It validates support hashes, builds project dependencies, compiles the two prior immutable supports and both new isolated modules, invokes leanchecker separately on each new module, and audits every constant belonging to either new module. See build.log, axioms.log and source-scan.log. The temporary audit harness is not production source.

## Result and remaining obligations
The exact native rational arithmetic obstruction now covers every arity n>1, including square starting arities. The existing CR remains partial because the all-width coordinate invariant and its binding to arbitrary actual primitive Ω words are still open. No budget-independent approximation obstruction is asserted. The remaining work is already in this same CR; no duplicate follow-up is opened.

## Integration and paper placement
Paper H, local/global successor response. Upon independent acceptance, integrate the two arithmetic modules together with their exact predecessor dependencies and register only the native scalar endpoint. Use it as an input to actual-carrier formalization, not as evidence for a physical clock or dynamical selection law.

Final isolated replay exit 0: 53 dependency jobs, two successful kernel replays, no warnings. All 38 candidate constants (including private and generated ones) have axiom sets within [propext, Quot.sound].
