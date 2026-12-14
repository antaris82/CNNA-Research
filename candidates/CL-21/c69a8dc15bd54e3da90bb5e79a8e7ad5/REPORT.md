# CL-21 — Ordered square-free spanning list on the actual Ω Response carrier

## Statement and scope

Native Lean 4.35.0, P15. Claim `c69a8dc15bd54e3da90bb5e79a8e7ad5` reserved at `b7903e683d39bbcda5d261f901c6c574354bd9a0` on source `4731140cac7afaba5fd51cb9c884e2ccc83a0943`; the reservation adds only the Dot event. Historical baseline SHA-256 `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`.

This is the minimal correction requested by independent countercheck event `67e3cd0ff60f44a6a7ef4ca90bc6e07d`. The prior sealed attempt stays untouched. Removed the local duplicate `cl21PowTwo` and imported `TreeAnalysis.DyadicPrecision`, using the actual public `_root_.twoPow` in the three counting endpoints. Its zero and successor clauses are definitionally identical; in particular the same list induction computes the same bound. The span, commutator seeds, and annihilator proofs have not changed.

For each base point `g : OmegaNode TreeN.zero` and finite list `L` of actual `OmegaHaarAnchorIndex` entries, work on `OmegaHaarNamedEnergyCompletion g` over `TreeR QStar`. Let `K_L` be the smallest linear span containing the actual pair-commutator images and invariant under the actual projectors whose indices appear in `L`. The module constructs, by propositional finite existence, a list `S_L` of commutator seeds that spans those images and lies in `K_L`, and proves
```text
K_L = span {eval(w,s) | w is an order-preserving sublist of L, s belongs to S_L}.
```
Here equality is pointwise logical equivalence of the two native inductive span predicates. For a duplicate-free alphabet, each enumerated word really has no repeated letter. If `m` is the unary depth of `L`, the displayed finite spanning list has exactly `2^m m(m-1)` slots for `m>0` and zero for `m=0`. Slots may be zero or repeat. This is a spanning bound, not an independence statement, actual dimension computation, or executable choice of vector frames from proposition-only inputs.

## Reuse and dependencies

- `Phase3_0105.Trace`: `LocalStar.Rootless.cnnaTrace_commutator_support` gives zero commutator or either orientation of a named real two-coordinate rank plane. `LocalStar.Rootless.r252_C_image` is used in the reverse direction as well: both coordinate vectors are actual commutator values in the crossed case, not auxiliary new directions.
- `Rootless_Global.G552HaarCompletionProjectionLaws`, `G556HaarCompletionProjectionGeometry`, `G557HaarCompletionModuleLaws`, `G558HaarCompletionCommutator`, `G559HaarCommutatorSkew`: projector idempotence, linearity, vector operations and definite pairing on the same carrier. `P_a P_b x - P_b P_a x` uses the actual defined difference.
- `Phase3_0117.WordBudget`: reuse `p3contSwapBudget` and its doubled triangle identity `p3cont_swap_budget_twice` to express the pair-slot count; no parallel integer or dimension representation.
- Searched P15's actual anchors, the review report `ProblemReview02.md`, the change list, the existing rank support and word budget. Pair-commutator support and adjacent-swap error were already formalized; neither is closure of an ordered-span list under a finite alphabet. CL-23 remains the distinct classical carrier bridge.

- `TreeAnalysis.DyadicPrecision.twoPow` (global FQN `twoPow`): use its existing `TreeN` recursion directly. There is no separate power implementation.

## Derivation and countercheck

Enumerate `G([]) = S_L` and `G(a::T) = G(T) ++ map(P_a,G(T))`, where the second term is list-map, not an assumed positive projection onto the span. Under a fixed containing source-span bound for all pair defects, induction on the alphabet establishes invariance. Acting by the leading projector on the headed part uses idempotence. A tail projector on the headed part uses the exact identity
```text
P_b P_a y = [P_b,P_a] y + P_a P_b y .
```
The commutator summand is already spanned by the seeds and the remaining summand uses the induction hypothesis on the tail. Thus no unsupported global commutativity, sorting termination, or quotient by zero is needed. Conversely, every listed vector applies an allowed word to a seed already in the invariant span. The generator list grows by doubling. The seed list uses two slots per unordered pair of positions, and uses skew reversal for the second orientation. Both claims are native-list depth equalities.

The native pairing annihilator of the span is also invariant by projector self-adjointness, and the projectors commute on that annihilator by skew-adjointness of their commutator plus definiteness of the pairing. This does not assume or prove a global orthogonal direct-sum splitting.

The recurrence retains the empty word, which is essential to absorb the commutator term directly. The individual operator words are not asserted equal when reordered: on a crossed pair, the nonzero commutator is precisely their difference. An alphabet of zero or one position has no pair seeds. Even for a longer commuting list the padded count can exceed the actual size of the span, since zero slots are allowed.

## Primary sources

Paul R. Halmos, *Two Subspaces*, Trans. Amer. Math. Soc. **144** (1969), 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5), [publisher's original, Theorem 2](https://www.ams.org/tran/1969-144-00/S0002-9947-1969-0251519-5/S0002-9947-1969-0251519-5.pdf#page=4), pp. 384–385, and the following commutant discussion on pp. 385–386. For this correction the AMS-indexed original extracts of Theorem 2 and its commutant discussion were rechecked; full PDF open was unavailable. The theorem supplies a bounded two-projection matrix over a possibly infinite-dimensional Hilbert space in generic position. It does not bound the dimension of that matrix's base space or cover arbitrarily many projections here. The finite native support is the prior actual `r252` result, and the present argument glues spans for a finite set of named cuts without assuming a classical Hilbert realization or interpreting a word as physical time. No novelty claim relative to classical projection algebra.

## Implementation and build evidence

One isolated module `FiniteResponseWordSpan.lean`. The diff from the first candidate is restricted to the new import, the removed duplicate definition, and the substituted count expressions. The actual dependency build, fresh isolated compile with unchanged span endpoints, and replay of the axiom probes are recorded in `dependencies.log`, `build.log`, `axioms.log` and `validation.txt`. No Mathlib, new registered modules, or default project build.

## Result and remaining obligations

The finite spanning version of CL-21 is addressed on the actual named response carrier. No rank minimality, unconditional finite-dimensional norm closure, AF or type-I assertion, primitive reflection synthesis, or continuity/closure statement for changing alphabets is added. CL-23 is already linked to P15 for the classical Hilbert bridge, not a new duplicate. No new blocking child in the proved scope.

## Integration and paper placement

Register only after independent verification and acceptance, e.g. as `Phase3_0117.FiniteResponseWordSpan`. Bind the exact new Lean endpoints to a native-only P15 subclaim before any completed-paper use. Paper C can cite the native finite generating certificate; the operator-norm and AF readings remain separately conditioned on the classical bridge. Register the actual integrated source and targeted host evidence in the shared catalogue at the same time as integration.
