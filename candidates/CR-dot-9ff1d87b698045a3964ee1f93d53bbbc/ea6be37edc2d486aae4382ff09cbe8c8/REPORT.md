# Native factor separation for consecutive Ω arities

## Statement and scope
Claim ea6be37edc2d486aae4382ff09cbe8c8 for CR-dot-9ff1d87b698045a3964ee1f93d53bbbc (CL-213 follow-up). Base 419362b56544b66bbcb1086f33afb52dfb52d186; isolated build at published reservation 26ce70ae9ff34b1b3e418ec43063e66189bd01ff. Write p for any native path count embedded in TreeZ, C=p³−p+1, D=(p+1)³−(p+1)+1. The endpoint path_factor_separation_coprime proves that |p| and |(p−1)CD| have only the unit as common divisor and likewise |C| and |p(p−1)D|. No infinite Ω profile, primitive word or rational square-class extraction is a hypothesis or a conclusion of this module.

## Reuse and dependencies
The catalogue/source search found LocalStar.NormalFormCompatibility: canonQ_coprime, nfDen_dvd, quotZ_mul_of_dvd, absN_mul_ofN and le_mul_pos. These are used rather than rebuilt; the last three identify the absolute-value divisor property from the explicit integral certificates. CR1aefTrace and R240_RotationOrders have arithmetic certificates for coprime trace numerators and denominators, not these successor energy factors. The preceding attempt 0ad003d3549f445180d26f86492a1dc5 supplies the square-start obstruction for the isolated coefficient, not its coprimality with adjacent factors. Dependencies are pinned in support.tsv.

## Derivation and countercheck
Proof author: Dot. Uses the earlier Dot analytical factor split from 8d5d1eedd9884b1caedd1fa493fc7b2b. Path induction proves C−1=3t: the change in C is 3p(p+1), so the witness updates by p(p+1). The second factorization is C−1=(p−1)p(p+1). Hence (C−1)²=(D−C)(p−1)t, giving an explicit Bézout identity for C and D. The other certificates follow from the residue of C and D modulo p, and of C modulo p−1. Multiplying unit combinations isolates each factor against the product of the other three. Finally, a common natural divisor gives signed quotients in the existing normal form library. Their Bézout combination would multiply the divisor to one. Taking absolute values proves that divisor is one. All the algebraic identities are checked with explicit polynomial certificates or ring rewrites.

## Primary sources
The original proposed factor separation is in the repository report for 8d5d1eedd9884b1caedd1fa493fc7b2b. The formal notions of divisibility and fraction normal form come from the project source LocalStar.NormalFormCompatibility. The result is a kernel proof on native counts and signed path integers, not an invocation of an external gcd or factorization theorem.

## Implementation and build evidence
Run bash replay.txt in the full repository with pinned Lean/Lake 4.35.0. It verifies support fingerprints, builds the named direct project targets, builds the isolated module and runs leanchecker, then audits all 33 constants of the new module. See build.log, axioms.log and source-scan.log. The temporary probe is not part of the mathematical source or production graph.

## Result and remaining obligations
Partial: the modular separation of p and C is now fully formalized for every path count. The remaining arithmetic link is the exact transfer from a rational square of the product to separate integral squares of the isolated factors. The normal form and the two coprimality endpoints provide inputs, not that transfer by themselves. Then the all-width coordinate obstruction must be bound to the actual primitive words; no budget-independent approximate obstruction is implied. These are the remaining pieces of this same registered requirement, so no duplicate follow-up is opened.

## Integration and paper placement
Paper H, local/global successor transport. The new arithmetic may support the eventual exact all-width obstruction. It supplies neither an intrinsic clock nor a choice of primitive schedules.
