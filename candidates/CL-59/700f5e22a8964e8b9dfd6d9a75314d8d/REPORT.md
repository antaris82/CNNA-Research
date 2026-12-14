## Statement and scope

CL-59 / F058, native. Claim base 39343282a3e4a6019b25a57e2709fe056ab17e78; reservation 917c0249e34606ccfc961899ec2d3ebb23909527. For every alphabet with the existing `TwoLetters` instance, every triple-path quotient rational \(x\), and every native path count \(n\), the existing value `archQ x` satisfies
\[
  \operatorname{archQ}(x)\le n \;\Longleftrightarrow\; x\le \operatorname{natCast}(n).
\]
Here the order on counts is `TreeN.PathLE`. The bound is non-strict, not a strict upper estimate and not a signed ceiling. Nonpositive inputs return zero; the value is exactly the original count on the count embedding, and for positive value \(n+1\) the corresponding interval is \((n,n+1]\). The API also states strict comparison, monotonicity, uniqueness and the additive upper estimate.

## Reuse and dependencies

`TreeAnalysis.RationalOrder` already defines `archTest`, `archRaw`, `archQ`, `findFirst_spec`, `findFirst_eq`, `archTest_raw` and `archQ_spec`. It documents leastness but exports only that the returned count is an upper bound. The existing `advRho_iota` in `LocalStar.BarycentricChoiceRetract` proves a separate vertex-ray case by its own bounded search argument. The new `advRho_eq_archQ` shows their two actual procedures return the same value at every existing barycentric point: they use the same test and both fuels are certified upper bounds. The endpoint `advRho_iota_from_archQ` checks the existing retraction via this equality. Neither production search nor any caller was changed.

## Derivation and countercheck

At a representative triple, unfold only the quotient lift and apply the first half of `findFirst_spec`: a count strictly below the returned value fails the test. This descends propositionally via `ind_mk`. Because `archTest x n = true` expresses precisely the native order bound, this gives necessity; monotone coercion and `archQ_spec` give sufficiency. Trichotomy in `TreeN` supplies the exact strict-bound statement, and antisymmetry gives equality and uniqueness. For the client, the Boolean comparison test agrees pointwise with the native `archTest`; `findFirst_eq` gives agreement for any successful fuel, not a new loop. Scratch probes checked zero, minus one half, one half, three halves and the embedded count two.

## Primary sources

The [Mathlib floor/ceiling interface](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Floor/Defs.html#FloorSemiring) is a direct library-design comparison: `FloorSemiring.gc_ceil` / `Nat.ceil_le` express the same lower-adjoint pattern on its natural-number embedding. The present certificate derives that pattern for existing `TreeN` and `TreeQ` without importing that library or treating a ceiling operation as a supplied ordered-field law. No novelty is claimed for the abstract relation.

## Implementation and build evidence

`C59ArchLeast.lean` depends only on the existing rational-order module; `C59ArchClient.lean` additionally imports the existing barycentric client. Lean 4.35.0 source hashes, registered targeted build, isolated replay and boundary-probe status are recorded in `build.log`; public axiom probes are in `axioms.log`. No built-in natural or integer arithmetic, Mathlib, classical choice, `native_decide`, `sorry`, or raised evaluator budgets in the candidate. The registered dependency build completed 103 jobs; both isolated modules and all five boundary examples passed without warnings, and 16 public axiom probes use at most propext and Quot.sound. No full-project build or host acceptance is asserted.

## Result and remaining obligations

Candidate ready for independent review, not integrated. No new required sub-obligation. The result is a least-bound API over the existing rational search, not a floor or ceiling on the completed reals, and not a claim about search asymptotics. A different implementation with the same leastness property can be compared by the uniqueness theorem, but is outside this candidate.

## Integration and paper placement

Consider placing the API after rational order and the equivalence near the barycentric retraction. This is native foundational API consolidation, not a new publication claim. No source, inventory export or released profile was edited.

