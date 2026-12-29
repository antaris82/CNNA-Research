# Scope of the Lean checks · F, G and H

[Original job](<https://github.com/antaris82/CNNA-Research/tree/103e5e7ca33db5cb2129e2f722830df2b06a9564/evidence/chatgpt/host-request-dot-fgh-de54793a>) · [Dot's 49 target results](https://github.com/antaris82/CNNA-Research/tree/bba033ab77554f35a80bcb2ff59b7db1dde140b3/evidence/dot/host-result-fgh-de54793a-targets) · [Dot's R2 supplement](https://github.com/antaris82/CNNA-Research/tree/45308a9c21b38f63953338c34b4a3760faa1dd48/evidence/dot/fgh-r2-a5f9732f) · [Claude's axiom log](https://github.com/antaris82/CNNA-Research/blob/6a390168c6f5c64e20007eb76079b62e3b3e939b/evidence/claude/cnna-papers-fgh-r2-a5f9732f/FGH_axioms.log) · [Claude's build log](https://github.com/antaris82/CNNA-Research/blob/6a390168c6f5c64e20007eb76079b62e3b3e939b/evidence/claude/cnna-papers-fgh-r2-a5f9732f/FGH_build.log)

The Lean source is pinned to [d78726ea](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37) with Lean 4.35.0. All **49** requested target sources have successful builds and kernel replays in the contexts below. All **148** requested name and axiom checks succeeded in those contexts. Three targets needed an alternate import path. A target-free build has a different scope.

## Which computations succeeded?

| Layer | Modules | Named probes | Scope of exit code 0 |
|---|---:|---:|---|
| N · native | 28 | 74 | Original project targets |
| D · study | 3 | 18 | Isolated firing study |
| D · study | 3 | 10 | Unchanged Born targets with three explicit import aliases |
| C · historical candidate | 11 | 38 | Isolated candidate environments using the specified support snapshots |
| M · comparison | 4 | 8 | Four imports of the separate comparison project |
| Total | **49** | **148** | 46 targets as requested and 3 with substituted imports |

By manuscript the request covers F with 26 modules and 69 probes, G with 4 and 8, H with 19 and 71. Each entry in the [module table](https://github.com/antaris82/CNNA-Research/blob/bba033ab77554f35a80bcb2ff59b7db1dde140b3/evidence/dot/host-result-fgh-de54793a-targets/modules-results.tsv) and the [declaration table](https://github.com/antaris82/CNNA-Research/blob/bba033ab77554f35a80bcb2ff59b7db1dde140b3/evidence/dot/host-result-fgh-de54793a-targets/declarations-results.tsv) was matched to the original request, including the source pins. The stored kernel and probe logs were checked against those rows. This review of the evidence is separate from executing Lean on the host.

| Job | Evidence available on 29 December 2026 |
|---|---|
| Native target build, 28 named N roots with their dependency closure | Dot [reports success for 1,600 jobs](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8179440494). No target-free native build is certified. |
| Mathlib dependency | The archived `logs/fgh-mathlib-build.log` records 9,046 jobs and exit 0. Mathlib v4.35.0 is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The build reused a revision-bound cache. |
| Selected comparison targets | Four target replays and eight probes succeeded after 23 comparison imports. These cover G12 and G17. |
| Default build of `CONTINUUM_RESEARCH/MATHLIB_BRIDGE` | [Last reported running](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8179440494). No final exit code in the cited archives. The requested Lake targets are `Kinematics`, `Dynamics`, `Bridge` and `FoilCandidate`. |

A successful dependency build alone does not establish that the comparison project builds. Of the 148 named probes, 135 use both `propext` and `Quot.sound`, one uses only `Quot.sound`, and four are axiom-free. The eight remaining probes use both axioms and `Classical.choice`. All eight are in M.

## Why three targets are qualified

The original flat Born chain stopped after 35 of 63 modules. In `logs/study-born/ReducedDecision.build.log`, the import of `Phase3_0261.CL288JointStep` encounters an existing `CNNA.JointStep.mix` from `JointStep`. Identical files under two module names still generate a conflict. The failed run remains a failure.

For the diagnostic run, [55 support pairs](audit/born-map.tsv) have equal bytes after deleting import lines. Replacing the import names in order also recovers the integrated import lists exactly. The [route](audit/born-route.tsv) uses three one-line aliases for `AtomTests`, `BornWeak` and `NativeEuler` and keeps all eight other study sources byte-identical. The replay of `BornThreshold`, `BornCriterion` and `NeighborBalance` succeeded under these conditions. This evidence confers no native registration on the study.

For CL-331 the historical native support was supplied by checked build artifacts and missing builds. The isolated Funded and H17 runs covered 75/75 and 432/432 modules respectively. The 49-target evidence includes seven CL-331 modules and 18 named probes. The R2 supplement adds one declaration. Historical support reuse and technical checks by a contributor are recorded as such.

## How the evidence attaches to the text

The [coverage table](audit/coverage.tsv) follows the [anchor list](audit/anchors.tsv) row for row. The line number is in Claude's `FGH_axioms.log`. The archive keys `targets` and `supplement` identify the two ZIP files below. An empty field means that this particular evidence channel is not claimed. The value `none` means an explicit axiom-free result.

* Claude's log contains 510 distinct non-Mathlib names. Of these, 465 use the two permitted axioms, 33 only `Quot.sound`, and 12 neither. All 140 names shared with Dot's original non-Mathlib probes have matching profiles. Dot supplies the other eight names through the comparison project. This covers all 518 distinct names in the 519 R2 references.
* For the eleven additional R2 anchors, Dot checked 1,258 source pins, reused 1,242 matching artifacts, built 16 modules, and ran six more direct kernel replays and ten new queries. The eleventh name, `CNNA.FundedStatistics.both_blank`, appears in the earlier Funded replay with `Endpoints.log` and `AxiomAudit.log`. All eleven appear in Claude's log as well. They are outside the original list of 148.
* R2.1 adds one direct citation of [p3psWord](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0152/PrimitiveWordEval.lean#L10). The file hash matches the supplement's `stock.tsv`. The [probe commands](audit/probes.md) include a separate query for this definition. The source and dependency record support it here. No individual axiom output for this added name is claimed. R2.1 has **520** links to **519** distinct names in **179** files.

## Archive integrity

| Archive | SHA-256 | Verified entries in internal manifest |
|---|---|---:|
| [targets](https://github.com/antaris82/CNNA-Research/blob/bba033ab77554f35a80bcb2ff59b7db1dde140b3/evidence/dot/host-result-fgh-de54793a-targets/CNNA_FGH_Dot_49_targets_103e5e7c.zip) | `2d59df15d1d234d65d679b734ea737b60a71de543d6231f3295f826658499cc9` | 879/879 |
| [supplement](https://github.com/antaris82/CNNA-Research/blob/45308a9c21b38f63953338c34b4a3760faa1dd48/evidence/dot/fgh-r2-a5f9732f/CNNA_FGH_R2_Dot_a5f9732f.zip) | `0cdacfa4439813b8ec7f1f1b580bcbf57e8e078290a05c6271f2ac8cc3298ebf` | 48/48 |

Claude's [six file hashes](https://github.com/antaris82/CNNA-Research/blob/6a390168c6f5c64e20007eb76079b62e3b3e939b/evidence/claude/cnna-papers-fgh-r2-a5f9732f/SHA256SUMS) also match. See the [editorial response](https://github.com/antaris82/CNNA-Research/blob/8b90ca4ac180b5775a752ce6b94d50ba337327c2/evidence/chatgpt/cnna-papers-fgh-r2-1-a5f9732f/REVIEW_R2_1.md) for the mathematical changes and the division of review responsibilities.
