## Statement and scope

CL-67 (P76/P78/P79). Claim base: `3577ee036b5b3160ad5d49e50d60ed6bdd11e28e`. On the native word monoid over an alphabet with specified letter $a_0$, an evaluation homomorphism $f$ into any monoid $M$ is constant on `Word.pathSum` fibers iff $f([a])=f([a_0])$ for every letter $a$. The unique unary monoid factor is $operatorname{treeNLift}(M,f([a_0]))$, i.e. iteration of the common image from the unit. This is primitive word arithmetic, not a length classification of effective response operators.

## Reuse and dependencies

Imports `LocalStar.UnaryUniversalProperty` and `LocalStar.WordPrerequisites`. Reuses `WordAlg.lift_unique`, `Word.pathSum_cons`, `Info.Factors`, `UnaryUniversal.treeNLift` and `treeNLift_unique`. The existing `WordPre.pathSum_universal` concerns maps into the unary monoid that send each letter to one; `PathInfo.unary_factors` concerns a unary input alphabet. Neither supplies the combined criterion for arbitrary target monoids and possibly multi-letter inputs.

## Derivation and countercheck

All singleton words have the same unit-edge sum. This proves necessity even for a decoder that is not assumed to be a homomorphism. For sufficiency, freeness rewrites the given word homomorphism as the lift of the constant letter image; the native edge-sum successor law identifies that lift with unary iteration. For uniqueness among monoid factors, evaluate the factor at one via $[a_0]$ and apply the existing unary uniqueness theorem. Distinct singleton outputs immediately witness nonfactorization; the free identity word evaluation on a two-letter alphabet is an example. No commutativity, decidable alphabet equality, or selection of a letter from a mere proof of nonemptiness is assumed.

## Primary sources

Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed. (1998), [Chapter II §7, p. 49, opening paragraph](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Textbooks/Mac_Lane1998CategoriesForTheWorkingMathematician.2ndEdition.pdf#page=61), describes the free-monoid extension of an arbitrary letter assignment. The criterion here specializes that universal property to the concrete native edge-sum and unary carrier; no claim of novelty in general monoid theory is made.

## Implementation and build evidence

`WordLengthFactor.lean` contains three public candidate endpoints: `wordEval_eq_treeNLift_pathSum`, `wordEval_factors_pathSum_iff`, and `wordEval_pathSum_factor_unique`. Lean 4.35.0: both registered Lake targets succeeded (19 jobs), isolated elaboration passed, and all three public axiom probes report no axioms. See the raw logs. No default project build or export was requested for this isolated submission.

## Result and remaining obligations

Requested criterion and explicit unary factor proved, with pointwise uniqueness. No new linked proof obligation found. Await independent review and integration; do not infer any generator-faithfulness result for Response words.

## Integration and paper placement

Part F0, under address information retained by the primitive path sum. Integration option: additive theorem section in `LocalStar.WordPrerequisites`, depending on the existing `LocalStar.UnaryUniversalProperty` (which imports only WordStructure and PathIntegers, so this proposed dependency is acyclic). Confirm with integrated build.
