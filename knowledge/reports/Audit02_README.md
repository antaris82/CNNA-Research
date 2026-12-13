# CL-14 Coverage Audit 02 — indexed, dependency-aware review

## Scope and evidence

Base: `CNNA_3.0204r_NativeReconciled_0205_Compact_FullProject(1).zip`, SHA-256 `e3b9694de3494ecea411103705129bbcdc7ace10f43571e5aeb719ef9a7afe54`. Audit 01 input and v0.13 paper hashes match the delivered records. The serial environment is extracted from the embedded HOST_0204r full evidence archive, not regenerated. Its direct `allTypeDeps` and `allValueDeps` fields supply T/V edges. The older `graph.tsv` is a narrower export and is not substituted for the serial environment. No project source or formal registry was changed; no new Lean run or literature review was performed.

This is a read-only review package, not a release or a replacement for the source archive. Native, classical comparison and isolated addenda remain separate. The delivered database contains the hash-checked source of all 3,007 queued modules, 69,923 native environment constants, 38,257 metadata rows, 33,734 registry rows, 6,778 comparison source headers, and 1,119,882 direct project-owned T/V edges. External direct references are retained in the original environment fields. The 2,349,824 total direct reference count is not the number of mathematical results. Internal/generated constants are not independent theorems. All metadata and registry names resolve to serial environment names. 109 native modules have no exported constants; their source remains in the queue. The index contains 25,941 environment-only constants without exported pretty-printed type in either metadata or registry, including 966 non-internal definitions. `PUBLIC_TYPE_GAPS.tsv` is the small targeted type-export request. Full source and direct dependencies are retained; missing types are explicit. Pretty-printed types can contain Lean's own ellipses; source lookup is the authoritative fallback.

## Review protocol and throughput

1. Use the batch plan for discovery; source path/phase and size are only navigation. There are 337 batches, including oversized single modules. No suffix filter or ranking deletes an entry. Each module belongs to exactly one batch. The estimate is a character budget, not a token count or a hard upper limit.
2. Inspect complete available statements once; inspect exact source and definitions when needed. For a selected construction, use T/V references and reverse references instead of reopening the same dependency tree. Distinguish source-level imports, type dependencies and proof/value dependencies.
3. Record per-result prerequisites, construction, proof, structural role, scope and literature status. Link equivalent or supporting results to a reviewed anchor only after semantic comparison. A short proof or a low reference count is not evidence of triviality; a frequently used arithmetic lemma is not evidence of novelty.
4. Keep a separate module disposition and a declaration-level coverage record. Until all relevant statements and objects have a disposition, the module stays partially reviewed or unresolved. Never promote a source match to a new kernel test. No full semantic review is claimed for a batch merely because it was printed or indexed.
5. Send the compact new group ledger and one combined probe file to Claude. Independent review should focus on scope, nonvacuity, genuine construction links and load-bearing definitions; reuse verified hash-bound host profiles where appropriate. Literature priority checks follow mathematical selection. Avoid repeated whole project exports and duplicate full archive copies.

`RETRIEVAL_BENCHMARK.json` records a single local test: 30 deterministic module queries, 366 identical metadata rows, repeated full TSV parsing versus indexed SQL retrieval. This is a retrieval-only benchmark against a deliberately simple repeated-scan baseline, not a comparison of AI reading speed. The final index was constructed in 7.608 seconds after integer edge IDs and reduced packet duplication were introduced. The first prototype took 8.137 seconds.

## Operation

Extract the optional `CNNA_CL14_ReviewIndex_0204r.zip` next to `review.py` (it contains only `review.sqlite`). Python 3 standard library suffices to query it.

```
python3 review.py list
python3 review.py batch 1
python3 review.py module Rootless_Global.G531HaarUnionNonDensity
python3 review.py source Rootless_Global.G531HaarUnionNonDensity
python3 review.py decl p3au_fixed_data_iff
python3 review.py deps p3au_fixed_data_iff
python3 review.py users p3au_fixed_data_iff
python3 review.py status
```

To regenerate without downloading the database, use the exact full project and Audit01 ZIPs and paper v0.13. `build_index.py` also needs `tar` with zstd support, and the original CL15 bundles placed under `CL15/` (included). Delete/rename any existing output database before regeneration. Then apply the reviewed dispositions:

```
python3 build_index.py PROJECT.zip CNNA_CL14_Audit_01.zip CLAUDE_PAPER_CONTRIBUTION_v0.13.md review.sqlite
python3 apply_review.py review.sqlite
```

`review.py` prints all available native statement metadata for a module, registry-only types, and identifiers of environment-only entries. Comparison and isolated modules are displayed as full source. Explicit source/proof lookup and T/V lookup are available. An unresolved generated declaration is not automatically discarded. Unbounded recursive dependency closure is deliberately not materialized in every batch; follow direct edges as needed. `MODULE_QUEUE.tsv` is the authoritative review queue, not the paper selection.

## New mathematical results

`NEW_GROUPS.tsv`: 20 groups, 70 distinct new native anchors in 27 modules, all absent from the previous audit's selected and v0.12 host-probe anchors. One anchor name already appears in the main text of v0.13 (`revisit_collision`); name matching is not semantic coverage. All statements were inspected via the host metadata, source ranges resolved and checked for the declaration name. Selected definitions and proof bodies were read, in particular G474, G531, LimitProbe, ProjectiveOrientation and G690; this is not a full proof-body audit for all 70. `NEW_ANCHORS.tsv` preserves each complete source range, original metadata statement, status, source SHA and direct T/V fields. 69 registry entries are `kernelgeprueft`, one (`r27TailTight_iff_exhaustion_cauchy`) is `integriert`; the latter is present in the 0204r serial environment, and is queued for explicit status reconciliation, not silently promoted. `NativeAudit02Probes.lean.in` is a combined future host probe, not an executed check.

Highlights:

- H01/H02: exact global energy gap for nested terminal constraints, correctness and equality of the canonical cut-fold solver and its DtN matrix. The latter is algorithmic correctness, not a runtime bound.
- H03/H08/H20: strong convergence under cofinal rational chart data, named energy Cauchy limits with cut tails and exact energy LUB, and precise conditional logical strength of tail tightness/response modulus. No unrestricted completeness is inferred.
- H04/H05/H06: tracked balanced boundary is characterized by finite approximation, with a closed operator graph; intrinsic graph equals its explicitly defined relative adjoint, has dense domain, is single valued and nonnegative. Resolvent parameter is uniquely `x+y`. Balanced real lift realizes the trace; minimum and uniqueness need the stated exterior, side-constant and tail-tight competitor conditions. Do not equate this with a general classical spectral theorem.
- H07: unit-energy incoming-edge witness, exact gap one on the incoming edge for every directed-union member, and non-density for each fixed root. If the *same* potential is separately approximable at every root, it is constant. Do not confuse intersection of the rootwise closures with closure of their union.
- H09/H10: for q=b+1>1, the native finite counting model has rate and multiplicity `(q-1)q^n`, cumulative count `q^N-1`, first inverse-power sum `N`, second `q/(q-1)^2*(1-q^(-N))`; the shifted physical-carrier mode energy identity is a separate link. Arbitrary rational finite-level multipliers and scaled Green inverse are exact. No Riemann-zeta claim or full continuum functional calculus.
- H11–H13: non-revisiting local history reconstruction; exact global schedule reconstruction from center sequence plus every local order; interleavings not seen by local orders and static DtN. Disjoint primitive edge tags do not force commuting two-star responses (shared vertex). These are distinct from the final-state-only history obstructions.
- H14/H15: prefix and coefficient-tail modulus characterize realization and extension domain; explicit squared residual rank approximation error. Distinguish a conditional extension from later full projection existence.
- H16: a single fixed **vector-valued** arity-limit probe separates the specified sign-family operators and induces their strong topology. No single scalar readout or arbitrary-algebra claim.
- H17/H18/H19: constructive prefix ultrametric, complex-line projection and projective distance; the latter's full data are unchanged by signed J exactly for constant signs. Nonconstant signs give a specific normalized pair whose original projective distance is zero and signed distance is one. Thus the optimizer Cantor family and the subset preserving the original projective geometry are different: the latter is the two global signs, in this pair-space model. This does not select between them or prove a global physical complex structure.

Cumulative partial module coverage: 106/3,007 (79 prior plus 27 new); 2,901 unresolved. No module is claimed fully semantically reviewed. The 20 result groups are draft mathematical dispositions for adversarial host review, not assertions of literature novelty.

## Claude handoff and limitations

Accept v0.13 C40 and Audit01 corrections. A01 remains conditional on independently deriving the commutator coefficient from actual compression entries; reproducing the scalar graph computation is not enough. C01 remains comparison-only, with non-unit converse witnesses. For N32, the no-reset argument is restricted to pairing-preserving maps fixing the ready state and orthogonal input: it does not exclude other global reset/reallocation protocols.

CL-15: original O6 rewind and DRP residual coupling bundles, including build/check logs, are included byte-for-byte under `CL15/`. Both ZIP CRC checks passed. Their named logs contain 13 and 11 profiles respectively. They are incoming evidence, not this run's kernel checks. Please independently replay these against the appropriate base, review actual Lean statements, and do not infer general primitive-gate lower bounds from fixed rewind length or universal stochastic results from the rational counter model.

For H01–H20: run the combined native probe, check the selected carrier definitions and stated hypotheses, and pay particular attention to H05/H06/H07/H16/H19. Review the 966 missing public definition types via one targeted export (do not create a repeated series of single-module exports). CL-10 remains open. Literature priority unassessed unless explicitly marked classical background; no DOI-only verification is claimed here.
