# CL-81 — Constructive cut escape for every undirected simple ray in Ω₀

## Statement and scope

Claim `4c98c01bccd845fcae848010e030ecda`, base `784bf12219f6de88db33c48421c908ba4d6c6fae`, reservation `6893ce95ed55d60291038ce1fc05037b64bfc733`. Native Lean 4.35.0. For every `r : OmegaUndirectedSimpleRay TreeN.zero` and every finite list `S` of removed vertices, construct
[
B(r,S)=\sum_{w\in S} (1+\operatorname{omegaComputedDistance}(r_0,w)).
]
Entries are counted as listed, so duplicates are allowed and can only increase the stated bound. For all (k,l), both (r_{B+k}) and (r_{B+l}) avoid (S) and are connected by actual `OmegaFiniteCutReach` in the complement. The endpoint is the existing `OmegaUndirectedTailAdmissible` contract, not a weakening to double negation. The same bound works for every simple ray from the same origin. The distance argument in this candidate is on `TreeN.zero` only. No global forward/backward decision, quotient classification, or minimum escape time is claimed.

## Reuse and dependencies

- `Rootless_Ends.H1e6aUndirectedRayDirection`: actual ray type, parent adjacency and injectivity; `omegaPrimitiveAdjacent_iff_step` translates adjacency into the primitive step needed for complement reachability. `H1e0FiniteCutReach` supplies the exact reachability predicate. `H1e7aUndirectedTailAdmissibility` supplies the target, but only its definition is needed for the new admissibility proof. Its conditional and double-negated theorems are neither assumed as conclusions nor replaced.
- `Rootless_Global.G38ConfluentExactSeparation`: existing cone invariance away from a primitive cut edge and the reverse separation-to-geodesic implication. `G31ConfluentOrderedPath` and `G35ConfluentPathNoRepeat`: count of each upward arm and duplicate-freeness of the two-arm edge list. `G45ComputedConfluentGeodesic`: total computed path and its exact length. `Foundation.ListSums.sumL_sub_carrier` and `sumL_le` give the finite inclusion count, reflected back with `TreeQ.pathLE_of_natCast_le`; this use of the native rational tower is proof-only.
- The existing `omegaRayEdges` in H1ForwardRays is based on a supplied forward-label ray, not the current undirected simple ray with local orientation. No unconditional endpoint on all undirected Ω₀ rays or matching explicit distance proof was found in the prior source search.

## Derivation and countercheck

At a fixed step, compare the two actual parent coordinates with native decidable equality and store the edge in its canonical parent-to-child orientation. The two possible endpoint orderings are verified. Two equal stored edges would identify their two endpoints. Equal traversal direction gives equal indices by ray injectivity; reversed traversal would force (i=i+2), impossible in TreeN. Thus the finite prefix has exactly (n) distinct edges.

Fix one prefix edge with index (i<n). The segment before the edge preserves membership in its forward cone, because every earlier edge is different. The segment after it also preserves membership, by the same argument on later indices. Exactly one endpoint of the chosen edge is in its forward cone. Hence the edge separates (r_0) and (r_n), and G38 puts it in the actual G45 two-arm geodesic list. Counting the two duplicate-free finite lists gives (n\le d(r_0,r_n)). The proof establishes the inequality needed here and does not rely on an unproved assertion about all simple routes.

If (r_{B+k}=w\in S), then (B+k\le d(r_0,w)<B\le B+k), a contradiction. Neighboring tail vertices therefore give allowed one-edge steps; finite induction and reversal connect any two tail vertices. There is no search for the first forward edge, nor any need to decide whether one ever exists. The bound is calculated from (r_0) and the finite list alone. Its code does not sample the ray at positive indices. On the spine-backward ray, kernel examples check the empty cut, the start vertex alone, and start plus its first parent, giving 0, 1, and 3. The arbitrary-ray endpoint is also replayed with its exact type.

## Primary sources

- Reinhard Diestel, *Graph Theory*, 5th ed. (2017), [publisher](https://link.springer.com/book/10.1007/978-3-662-53622-3), [author's text](https://daiwz.net/course/disc_math/2023/Diestel_Graph_Theory.pdf#page=33), Theorem 1.5.1(ii–iii) and §8.1 on rays and ends. The checked tree comparison is uniqueness of the linking path and disconnection upon edge removal. The present proof uses native Ω cone invariance plus G45 and provides an explicit bound; the textbook path statement is not imported.
- Rudolf Halin, *Über unendliche Wege in Graphen*, Math. Ann. 157 (1964), 125–137, [DOI and primary publisher record](https://link.springer.com/article/10.1007/BF01362670). Bibliographic record checked; the publicly indexed scan excerpt on comparing ends is contextual, not a verified source for this particular bound. No claim to prove Halin's results or novelty of classical finite-cut tail connectivity.

## Implementation and build evidence

`CutRayEdges.lean`, `CutRayDistance.lean`, and `ConstructiveCutEscape.lean` are isolated outside production. Targeted registered dependencies: H1e7a, G38 and G45. Three candidate modules build in their dependency order, then `BoundProbe.lean` and `AxiomCheck.lean` replay. Recorded logs specify exact revisions, build output and the 20 public axiom probes. Allowed axioms only: `propext`, `Quot.sound`. No `Classical.choice`, `native_decide`, `sorryAx`, Mathlib, or new axioms. Replay with `bash replay.txt <absolute-candidate-path>`.

## Result and remaining obligations

Solved as an isolated native candidate: unconditional, explicit finite-cut admissibility for each undirected simple ray on Ω₀. No required new child. The axis-general result and a global orientation decision are outside this scope; neither is needed for the cut result. The sum bound need not be sharp. No integration or final closure asserted.

## Integration and paper placement

Register as a downstream leaf of the free-response computed-geodesic layer, or as a separate bridge importing the three existing dependencies. Do not insert G45 upstream into the old Ends definitions. The isolated import graph builds with the existing package and needs no back-import or production layout change. Integration, registry update and independent host validation remain separate. Catalogue as a native Ω end/cut result with exact scope; no physical interpretation.
