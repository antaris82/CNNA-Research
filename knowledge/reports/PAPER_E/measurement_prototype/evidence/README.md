# Review 4 follow-up and verification boundary

Editor Jan Seeck. Formalization team OpenAI (Sol 6.x, Astra 6.3, Dot). Review team Anthropic (Claude Opus 5.5, Fable 5.2). Claude authored the four tracking modules and proposed the old-cell extension. The new Lean development and paper argument require independent review. This is an unsealed study. No catalogue event, external scholarly peer review, acceptance or integration is claimed.

## Sources and attribution

The [review parent](https://github.com/antaris82/CNNA-Research/commit/2740925a3520dceae1bdddf917c50d8f7d002646) contributed 93 unchanged proof modules. Its three earlier Dot bridges were received as files and first committed by the author of the parent. There is no assumption of a prior separate Dot commit for these files. The [previous review record](https://github.com/antaris82/CNNA-Research/blob/2740925a3520dceae1bdddf917c50d8f7d002646/knowledge/reports/PAPER_E/measurement_prototype/evidence/README.md) describes the preceding round.

| New files | Authorship and scope | Countercheck |
|---|---|---|
| 4 Tracking modules | Claude, original bytes. D0 assumes a bounded nondecreasing dose history. | [144 declarations, 26 theorem constants](ClaudeAudit.log), [kernel](ClaudeKernel.log) |
| 6 Dot gain modules | Dot, original bytes. General bound, unit-gain specialization, actual terminal energy and absence of full records. | [262 declarations, 60 theorem constants](DotAudit.log), [kernel](DotKernel.log) |
| 7 adapter modules and the CL-287 dependency | Dot. [File rename and imported candidate](../adapter/README.md). | [605 declarations including TwinMirror](AdapterAudit.log), [kernel](AdapterKernel.log) |
| 8 fixed-gain modules | OpenAI. D1, both gain ranges, mean increments, constructive barrier and conditional offset test. | [Proof map](../fixed/README.md) |
| 8 self-contact modules | OpenAI formalization of the D2 proposal with latency, finite bench, conservation and counterexample. | [Proof map](../regrowth/PROOF.md) |

## What was rerun

- Lean 4.35.0. All [1,176 project](products.tsv) and [142 study or candidate](studies.tsv) source checksums were verified locally and their Git blobs matched to the review parent. The additional CL-287 dependency is included in the 127-module count. Its SHA-256 matches the adapter pin.
- Matching production objects were reused with targeted builds for missing imports. A full catalogue build was outside this review. All 142 upstream entries were staged and built, including a one-line import adapter after checking that both JointStep source files are identical.
- [127 proof modules](build.log) compiled with warnings as errors in the study staging directory. Final source bytes were checked against this staging directory before running the probe, kernel and drivers. The [clean replay script](../replay.py) recompiles into a fresh directory. It includes every new folder and checks the dependency inventories. This author run reused the staged objects after checking their source bytes.
- [Axiom inspection](axioms.log) covered 6,312 declarations including 1,732 theorem constants in the combined import order. Only `propext` and `Quot.sound` occurred. The [module replay](kernel.log) covers all 127. The [additional replay](selected-kernel.log) covers 141 upstream studies excluding the empty adapter and 13 production imports. No Mathlib module or scalar bridge supplies a premise.
- [Lean executions](executed.log) check all six comparison bits in 21- and 64-block runs and the two normalized gain tests. The two drivers are outside the 127 proof modules. [The interval check](recheck.log) re-evaluates the old-cell and fresh-cell maps at two precision schedules. The two scripts for short chords and simultaneous completions also ran. Other unchanged historical check logs are inherited from the parent.
- [Manuscript](../CNNA_Two_Channel_Measurement_Prototype.pdf) built twice with pdfLaTeX, 23 pages. Sections 8.9–8.11 separate kernel results from the angular proof, finite calculations and H12. The reference experiment and detector-response citations are carried over from the previous draft.

## What the proof check cannot establish

The native relation `Marking` requires witnesses identifying full and subunit projections. A universally decidable real equality predicate has not been introduced. The changing-offset inequality in `captured_shift` is proved for those witnesses. The angular finite cover, extraction of an endpoint in each window and the final bound on empty blocks are ordinary mathematical arguments. The threshold law, prepared rotation, fresh reserves and use of the stored projection in feedback are apparatus choices. No theorem converts a full unit projection into a material click.

## Review inputs

The following hashes identify the received files. The source files and compact new verification logs suffice for replay.

~~~text
4620e1898ce09eb258b3befad022c3cb0a8e2936bdba55f3b17d20a7ef8cc8e3  2026-12-23_CNNA_Dot_Detektoradapter(1).zip
ebd65a5187fd15f1799748e9aeb08a52f6449b8e2cf0c45e73bf9eb79d8ff759  2026-12-23_CNNA_Dot_Review4_FixedGain(1).zip
522bbf2d8f67b610d1eaacb8f9ec09077f5fe55ffbd8a6a4ab3d6f49cf8f2187  PAPER_E_REVIEW4.tgz
2fc0e19c9025f5eebc4d22b7feed9263c84c98b0eaab7c292eca96e9cd9326b9  PAPER_E_REVIEW4_CLAUDE.md
c9c7823f1867c4e9fbf12c363ae3be9665b4668f60b5d881b895978c2b417f73  PAPER_E_TRACKING_DRAFT_CLAUDE.tgz
~~~

## The two declaration counts in Review 4

The [order probe](count_order.py) uses the [same 93 modules](parent-order.txt) with two different import orders. With their oleans on LEAN_PATH, run `python3 evidence/count_order.py` from the package directory. The [measured counts](count_order.log) reproduce both reports, regardless of which order was used by the earlier reviewer. Under alphabetical imports Lean attributes the generated equations `CNNA.PaperFNativeBinary.threeQuarterQ.eq_1` and `CNNA.PaperFNativeSampling.czero.eq_1` to TwoScales and FixedLimit, outside the selected set. In the parent order their owners are WindowBinary and CoupledInlet. The difference is 4,624 versus 4,622 declarations, 1,243 versus 1,241 theorem constants. Both equations are present in both environments. These counts are not counts of distinct mathematical findings.
