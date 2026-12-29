# S1 – direct source-link coverage (Dot, 29 December 2026)

Exact review series: `c502ae5d8ab9e0665750a0d6ca18f1b75b2049bf` (14 active TeX/PDF pairs, A.2R10, D.1R10, D.4R6). Exact canonical code snapshot `1f91a2127cb34fcc04724cb8ab4554310972d50e` (the newest catalogue-only registration of CL-392/393; no Lean file changed relative to 5d140c83). Re-run after the final chosen S1 revision if sources/links change.

## Counts

| Repository scope | Unique tracked Lean files/modules | Distinct directly cited paths in same scope | Ratio |
|---|---:|---:|---:|
| Native configured Lake modules (explicit globs, all resolved) | 3,427 | 686 | 20.02% |
| Four configured comparison-library trees (all paths under Kinematics, Dynamics, Bridge, FoilCandidate; no external dependencies counted) | 719 | 44 | 6.12% |
| Combined configured native + comparison | 4,146 | 730 | 17.61% |
| Other tracked Lean paths (candidates, research/evidence under knowledge, export tool) | 2,073 | 107 | 5.16% |
| All tracked `.lean` paths on main | 6,219 | 837 | 13.46% |

Across the manuscripts: 2,839 occurrences, 2,533 distinct `(commit,path,line range)` targets, 1,099 unique `(commit,path)` pairs across 28 commits, 985 distinct source paths across all referenced revisions. All 1,099 cited commit+path objects exist. 951 pinned file identities match their path byte-for-byte on the canonical snapshot (837 distinct paths); the remaining 148 identities have paths absent on main. Thus all 730 cited configured native/comparison module paths are byte-identical with their main counterparts. The 148 absent paths are 35 historical candidate paths, 75 historical knowledge paths, 38 evidence branch paths. Those are separate from compiled configured modules and should not be called production modules. 2,741 configured native modules and 675 comparison modules have no direct manuscript anchor.

The tracked historical `knowledge/module_roles.tsv` gives 108 native audit infrastructure modules, 30 regression-control modules, 8 pure import aggregators and 2,353 mathematical-or-support modules; 928 newer native configured module paths have no role entry in that historical inventory (none reclassified here by guesswork). No direct paper source link targets those 146 known audit/control/aggregator modules. Excluding only the known 146 yields a sensitivity calculation 686/3,281 = 20.91%, not the true coverage of nontrivial mathematical results, because the 928 unclassified modules and the support portion of the mathematical-or-support class still require triage. The comparison inventory lists 6 audit infrastructure, 4 alias/axiom reports, 4 import aggregators, 1 regression control, 493 mathematical-or-support modules, and 211 unclassified newer modules. Do not equate any of these file classifications with scientific importance or count every obstruction/counterexample as "noise".

## Method and limitations

Parse the active manuscript manifest and extract every pinned GitHub `.lean` source target in TeX (already verified against actual PDF URIs in the prior 14-paper reviews). Deduplicate by `(revision, regular source path, first line, last line)`, by `(revision,path)`, and by path alone separately. The denominator is all tracked `.lean` paths or the exact configured module set, not any external Mathlib dependencies, generated caches or historical snapshots counted multiple times. Native `lakefile.toml` has explicit globs; comparison `lakefile.toml` has the four recursive globs. Verify existence and Git blob equality, classify on the exact canonical tree. The accompanying script, JSON and TSV inventory allow reproduction and identify starting points for future catalogue exploration. One link can point to many declarations and many links can refer to one result; 2,533 targets are **not 2,533 theorems**. A file being referenced is not exhaustive semantic coverage. Uncited modules may be proof dependencies, auxiliary material, already reviewed, obstructions or unrealized research paths. A transitive kernel closure measures dependencies, not manuscript coverage or scientific understanding. This is a conservative structural inventory, not a new catalogue replay, not a full mathematical review, and not a claim about a fraction of all possible results. The percentage is descriptive, not a quality metric or a goal to maximize.

## Suggested wording (Z.1; short cross-reference A.2/Y.1)

> The papers are a selective account of connections judged worth explaining, not a translation of the Lean corpus or an exhaustive map of its conclusions. In the reviewed snapshot their 2,839 Lean links identify 2,533 distinct revision-bound source locations, and directly cite 686 of 3,427 configured native modules (20.0%) and 44 of 719 configured comparison modules (6.1%). This measures explicit references, not the fraction of verified mathematics, nor the fraction of potentially nontrivial results already found. A module can enter a proof without appearing as a direct reference. The corpus also contains audit and control modules, supporting lemmas, unresolved research directions, and rigorous obstructions. Which additional connections are worth explaining remains an open research task.

No new Lean execution, manuscript changes, canonical publishing event or S1 approval.
