# Native square-gap sublemma for the Ω successor obstruction

## Statement and scope
Claim 0ad003d3549f445180d26f86492a1dc5 for CR-dot-9ff1d87b698045a3964ee1f93d53bbbc (linked to CL-213). Claim base 002b518f08573221a40850932db64f267928f84e, reservation and build source 547abcce13736a2df969cd0fd2edc19e9dc1a523. On the native triple-path rational field QStar, if the start arity p equals a*a for a native path count a strictly greater than one, p*p*p − p + 1 is not the square of any native signed path integer. The arithmetic result is universal over such a, not a finite check. Its scope is the polynomial coefficient; it is not the projector or approximate-execution theorem.

## Reuse and dependencies
The checked imports are TreeAnalysis.RationalOrder and LocalStar.PolyIdentity. Use TOField.natCast_lt, natCast_nonneg, mul_le_mul; TreeN.le_or_lt and succ_le_of_lt provide the discrete alternative. TreeZ.nonNeg_or_neg_nonNeg and nonNeg_eq reduce an arbitrary signed path integer to a nonnegative path count without classical choice. TreeQ.natCast_eq_ofZ and ofZ_mul identify its square on QStar. The existing candidate reports identify the coefficient and an analytical square-class proof; the sealed all-word result for binary-to-ternary does not provide the universal square-start coefficient lemma. No sealed sources or production configuration change.

## Derivation and countercheck
Proof author: Dot. This formalizes Dot's earlier analytical square-class step in the 8d5d1eedd9884b1caedd1fa493fc7b2b report. No external draft proof is imported. Write C(a)=a⁶−a²+1. The lower gap C(a)−(a³−1)² is a²(2a−1); the upper gap (a³)²−C(a) is (a−1)(a+1). Both are positive for a>1. A native path count is either at most the predecessor of a³ or at least a³; monotonicity of nonnegative squares excludes both cases. The signed integer square reduces to the nonnegative case. The endpoint one_boundary is an exact negative control: a=1 cannot be included. Further polynomial certificates give p³−p+1=1+(p−1)p(p+1) and C(p+1)−C(p)=3p(p+1); these are identities, not a native coprimality transport theorem.

## Primary sources
The original evidence for the task-specific coefficient is the prior repository derivation in candidates/CR-dot-9ff1d87b698045a3964ee1f93d53bbbc/8d5d1eedd9884b1caedd1fa493fc7b2b/REPORT.md, section “All-arity analytical square-class strengthening”. The primary definitions of the signed path integers and their ordered rational embedding are Foundation/Numbers/TreeNumbers/PathIntegers.lean and Foundation/Completions/TreeAnalysis/RationalOrder.lean. This formal arithmetic note relies on those definitions and kernel-checked identities, not an external number-theory result.

## Implementation and build evidence
SuccessorSquareGap.lean, pinned support.tsv, build.log and all-module axioms.log. Run bash replay.txt from the complete repository checkout with Lean and Lake 4.35.0 on PATH. It invokes the two direct Lake targets, compiles the single unregistered candidate module, runs leanchecker, and scans all constants of the new module using a temporary environment probe. The evidence is from the isolated clean source tree at the published reservation. Polynomial identities use explicit PE terms and decide +kernel.

## Result and remaining obligations
Partial. The strict gap and signed path-integer nonsquare are kernel-checked. Still needed in this existing CR: certify the modular factor separation and integral-square transfer from a rational square-class witness (including the factor 3), connect it for every width to the actual Ω primitive-word invariant, and handle approximate execution separately. This continues the same registered obligation; it does not introduce a duplicate child. No statement about physical time or selected primitive schedules follows.

## Integration and paper placement
Paper H, local/global successor transport. The module would serve as native arithmetic support for the all-width obstruction, not as a substitute for the actual-carrier or approximate-control argument.
