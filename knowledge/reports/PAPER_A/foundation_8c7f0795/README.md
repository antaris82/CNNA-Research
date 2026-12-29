# Paper A · Foundation (F0) — declaration coverage

[Review #101](https://github.com/antaris82/CNNA-Research/issues/101) · [Manuscript and original audit](https://github.com/antaris82/CNNA-Research/tree/8c7f0795e27a805d37e1ab5d1c5e43045bf7a3eb/evidence/chatgpt/cnna-paper-a-foundation-ea92ffe2) · [Code](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37) · [Catalogue base](https://github.com/antaris82/CNNA-Research/tree/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b) · [Catalogue event](../../../catalogue_events/chatgpt/fd3e3f2de7a842a786e82d08e73ddacc.json)

The first edition links 492 occurrences to 417 distinct native declarations. The catalogue at `ca18b7e3a5d547fea0e4ee90c2332eae` had individual rows for 368. All 49 other declarations already had their own Lean names in the database. They lacked rows in `anchors`. [R1](https://github.com/antaris82/CNNA-Research/commit/b1845303288119eca295f7bde355ffba0686dbae) preserves these links and adds one for `TreeR.nonempty_apartW_of_apart`, a row already present in the catalogue. Both editions therefore have exactly the same 49 gaps at their code pin. R1 has 493 links to 418 distinct declarations. The [crosswalk](alias.tsv) records the searches for each name. The [coverage table](coverage.tsv) gives the source location, manuscript page numbers, axiom profile and replayed identity of every linked declaration in R1. The [R2 review candidate](https://github.com/antaris82/CNNA-Research/commit/5a33b4f4fdfe68b34db05c1bd932135b2a66af5e) has the identical 493-row register.

## How to distinguish mentions from existing anchors

1. Replay the catalogue events through the previous event. Check exact field values in all 70 catalogue tables. Of the 49 names, 47 occur as `downstream_candidates.dependent`. The two remaining names, `Ray.prefixTopology` and `Topology.Chart`, occur as `direct_dependencies.dst`. Other hits overlap. The mentions in P77 and CL-97 are historical context.
2. Compare each name with the 20,375 existing anchor IDs. Test file and end line, overlapping source intervals, normalized short names, type and value hash pairs, statements and declaration bodies with block comments, whitespace and the declared name removed. Check candidate matches against the native source and the pinned HOST_0206 export. No matching anchor was found under a different name. The comparison tests source identity. It does not decide mathematical equivalence of arbitrary Lean terms.
3. Four names share a normalized suffix with other declarations. For example, `TreeQ.instTField` belongs to a different carrier from `FracQ.instTField`. The sole overlapping range, `Topology.Chart.g`, is a field of the structure. Three generic statements recur with different bodies. `FracQ` has type `Type`, and `TreeR.DecidableZero` and `TreeR.IntervalsConnected` are different properties of an ordered field. A zero value hash on an inductive declaration cannot identify the structure on its own.

## Scope of the addition

The event adds 35 theorems, 12 definitions, one instance and one structure in Lean source terms. In the export the instance is a definition and the structure is inductive. Ranges, statements and direct dependencies come from `knowledge/host0206/decl_meta.tsv.gz` and `environment.tsv.gz`. The module, file digest, declaration and end line agree with the manuscript audit. In 41 cases the source interval starts before the declaration keyword. The 713 distinct outgoing edges are the 220 type and 493 value dependencies of these rows, using `typeDeps` and `valueDeps`. The independent catalogue identity computation uses the full dependency closure.

| Native module | Before | Added | After |
| --- | ---: | ---: | ---: |
| `BoundaryTopology.BinaryEncoding` | 0 | 2 | 2 |
| `BoundaryTopology.Cylinders` | 0 | 3 | 3 |
| `BoundaryTopology.ManifoldConditions` | 2 | 6 | 8 |
| `BoundaryTopology.PrefixTopology` | 0 | 6 | 6 |
| `BoundaryTopology.RealLineManifold` | 0 | 1 | 1 |
| `BoundaryTopology.TopologicalObstructions` | 0 | 6 | 6 |
| `TreeAnalysis.ApproxClosure` | 0 | 2 | 2 |
| `TreeAnalysis.FoundationsClosure` | 3 | 3 | 6 |
| `TreeAnalysis.FractionCharacterization` | 3 | 10 | 13 |
| `TreeAnalysis.PrimitiveDataScope` | 0 | 6 | 6 |
| `TreeAnalysis.RayEncodingSymmetry` | 0 | 1 | 1 |
| `TreeAnalysis.RayFiniteStageCriterion` | 0 | 1 | 1 |
| `TreeAnalysis.TrackedExpressions` | 0 | 2 | 2 |

All thirteen modules retain `semantic_complete=false`. The added rows are `inventory_only`. Existing review decisions, profile links, scope classifications, obligations and Lean sources are unchanged. A separate reconstruction of the native dependency graph over 121,473 constants gave the same 49 revision digests as the event replay. The event records coverage only. [Claude](https://github.com/antaris82/CNNA-Research/issues/101#issuecomment-8178237224) and [Dot](https://github.com/antaris82/CNNA-Research/issues/101#issuecomment-8178509580) assessed manuscript R2. Their positive findings apply to that manuscript. The catalogue change has its own technical verification and publication process.

## Recheck

Run `python3 knowledge/validate_review.py preflight` on this proposal in a clean full checkout. In the rebuilt database, join `anchors.anchor_id` to `_review_identity.target_id` and `_review_status.target_id` with `target_kind='anchor'`. Filter on the names in [coverage.tsv](coverage.tsv). Each must occur once, match the reported revision and source, and have `identity_mode='native_kernel_closure'` with `binding_completeness='complete'`. For all added rows, compare the direct edges by source, destination and dependency kind. Check that the thirteen module counts equal the per-module anchor counts. For the pre-change finding, run the manuscript's original `check_catalogue.py` at its pinned code revision. That script deliberately checks the old catalogue head.
