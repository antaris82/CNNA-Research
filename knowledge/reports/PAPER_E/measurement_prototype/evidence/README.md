# Review 16 · Coherent record and apparatus limits

[58 new modules and author checks](review16/README.md) · [Axiom audit](review16/axioms.log) · [Dependency rebuild](review16/rebuilt14.log) · [Finite calculations](review16/control.log)

The 498-module study preserves all 440 inherited Lean sources. Reviews below cover their own versions.

# Review 15 · Unitary transfer and control requirements

[46 new modules and author checks](review15/README.md) · [Actual reservoir replay](review15/reservoir-kernel.log) · [Control samples](review15/control.log) · [Independent review questions](../REVIEW15.md)

The 440-module study preserves all 394 parent Lean files. One existing reservoir source was added to the product inputs. Earlier logs below describe their own revisions.

# Review 14 · Autonomous source and receivers

[50 new modules and author checks](review14/README.md) · [Two regimes](review14/control.log) · [Trace](review14/trace.csv) · [Requested reviews](../REVIEW14.md)

The 394-module study preserves all 344 parent Lean files. Earlier checks below apply to their own revisions.

# Review 13 · Linked source and receiver timing

[32 new modules and author checks](review13/README.md) · [Clock calculation](review13/control.log) · [Record trace](review13/trace.csv) · [Requested reviews](../REVIEW13.md)

The 344-module study preserves all 312 parent Lean files. Earlier checks below apply to their own revisions.

# Review 12 · Source, autonomous phase control and timing

[46 new modules and author checks](review12/README.md) · [Two independent reviews requested](../REVIEW12.md) · [Source comparisons](../source12/Sources.md)

The 312-module study contains the earlier 266 sources unchanged. Each historical replay command refers to the version of the script in its own revision.

# Review 11 · Author checks for the time and lag extension

[28 new modules](review11/README.md) · [Review request](../REVIEW11.md) · [Sensitivity analysis](../noise11/README.md)

# Review 9 · Author checks at the variable-gap extension

[Scope, sources and independent review request](../REVIEW9.md) · [Rebuild instructions](../README.md#reproduce-from-a-checkout)

The base is Dot's unsealed revision 766c40944f8e5801d1476d4cf171ec81ade811f4. The 234 parent proof files were retained byte for byte. The four additions are OpenAI's FastAdmission, FastOptimal, FastRows and FastRun. They reuse Dot's variable-spacing and transport results and the existing H12 machine. The study has no Mathlib bridge. The evidence below is an author replay. It does not record an independent approval.

| Check | Evidence and scope |
|---|---|
| Inputs | [1,176 project pins](products.tsv), [142 prior study pins](studies.tsv), [18 additional local calibration files](rigidity.tsv). Source hashes were verified. Only the pinned module names are resolved. |
| Build | [Lean version](review9/toolchain.log), [238 study files](review9/build.log), [142 upstream entries](review9/upstream-order.log). All were rebuilt with Lean 4.35.0 and warnings as errors. JointStep uses the existing one-line re-export after checking byte equality with CL288JointStep. |
| Axioms | [All selected declarations and targeted probes](review9/axioms.log). In this import order 11,086 declarations, including 2,648 theorem constants, depend only on propext and Quot.sound. Generated declarations may change owner on reordering. |
| Kernel | [Full package](review9/kernel.log) and [separate replay of the six modules from Dot and OpenAI](review9/focus.log). |
| Local calibration | [Probe](review9/rigidity-axioms.log) and [replay](review9/rigidity-kernel.log) include the previously separate Rigidity and LocalApparatus endpoints. The 18 additional modules cover 889 declarations, including 254 theorem constants. They are outside the 238 count. |
| Execution | [Contact trace](review9/contacts.csv), [verified outputs](review9/executed.log). These checks run the Lean contact program for 21 and 64 blocks and the finite gain example. The variable-schedule tables use separate Python interval computations. |
| Timing | [Two schedules and receiver replays](pause_recheck_9.log), [flight offset controls](arrival_check_9.log), [Dot's 8.1 calculation](variable_check_9.log). Both precisions reproduce the earlier schedule and event hashes. |
| Numerical audit | [Short arcs](net_independent_9.log), [experimental aggregates](experiment_check_9.log). These are separate calculations. The three-channel density, spacing estimates, four-tick consequence and uncertainty diagnostic are not new Lean theorems. |
| Paper | Two pdfLaTeX passes. 40 pages, no unresolved references or overfull boxes. |

**Build method.** The workspace contained a partially reusable build of the project. Of 1,176 production module sources, 1,135 had a cached object and identical source, and 41 needed compilation. No clean build of the entire production tree is claimed. Missing production objects and study modules were staged by their import order, with independent modules compiled in parallel. The staged sources were checked byte for byte against the replay inputs before the declaration probe and kernel run. For a fresh review the shipped replay.py compiles the corresponding files in its own temporary directory. The supplementary calibration check also runs there. The 142 upstream entries are not included in the declaration count or the 238-module kernel claim.

**Recovery.** Two simultaneous large leanchecker processes stopped with signal 9. The 238 package checks were repeated from the staged objects, in groups of ten for the first 220 and one group of 18 for the remainder. The 18 separate calibration modules were recompiled and checked in groups of six. The replay script limits kernel threads, uses small groups and writes a partial transcript after every successful group. The failed attempts supply no part of the final coverage claim.

## Incoming review fingerprints

These are checksums of the reports supplied for review of 946e9cbb. The report in the archive matches the separate Review 8 report. None of these reports covers this revision.

~~~text
85bcee37d2279e07ad1d65ea4190168537b87769e85e561262a4ac7dee6ab41b  PAPER_E_REVIEW8_CLAUDE.md
e775f86cb4b2f8e9a72eaf04a3eebf4cdbd53ada1e5a96345e8a070f5e40b60a  PAPER_E_REVIEW8.tgz
7d41ccfd9d4db359cd644ff46d870b624344f6ffb614a09d0ab1517e27116cad  PAPER_E_FULLTEXT_CHECK_CLAUDE.md
~~~

The following records are historical. The aggregate files outside review9 retain their previous contents.

# Review 8 · Author verification

Review parent c856900ad84498fb1ef6b435f0dbd17160a8aa39. All 201 parent proof modules are unchanged. This branch is an unsealed study. No new acceptance, reservation, catalogue event or integration is recorded.

| Test | Result |
|---|---|
| [Toolchain](toolchain.log) and [build](build.log) | Lean 4.35.0. All 232 selected modules compiled from source in a fresh temporary directory with warnings as errors. |
| Source inventories | 1,176 project pins and 142 upstream study pins verified. The final replay used previously compiled upstream objects via the reuse option. No fresh project-wide lake build. The prior upstream order file is retained as a staging reference. |
| [Axioms](axioms.log) | 10,901 declarations including 2,622 theorem constants for this import order. The only axiom dependencies were propext and Quot.sound. Generated theorem ownership can change with import order. |
| [Kernel replay](kernel.log) | 232/232 via leanchecker. Each module name was required in its output. |
| [Executed Lean controls](executed.log) | 21 and 64 blocks reproduced, six bits per row. The two 21-block normalized gain tests returned false at 202 and true at 203. |
| [Silent intervals](padding_check_8.log) | Original two dark rows and 0 through 8 extra ticks per early and late contact. 6,000 blocks at 96 and 192 binary places. Startup excluded from block errors. |
| [Cumulative error](finite_margin_8.log) | The first table uses only a coarse growth bound. The last three lines sharpen it for gain two by evaluating the lower trajectory. |
| [Local clocks](clock_check_8.log) | Separate first unit output and first permitted advance, including nonzero counter offsets. |
| [Seven rows](ray_independent_8.log) | 128 rational subintervals, derivative enclosure and exact last weight. This recomputes the DRP control independently of ray_check.py. |
| [Counter controls](check_8.log) | Rational state and setting checks, exact subdivisions and three-channel balances. |
| Manuscript | Two pdfLaTeX passes. 37 pages with no unresolved references or overfull boxes. |

The five Dot Lean sources were compared bytewise with the supplied zip. The corresponding CL-287 and mirror pins are checked separately, including the disambiguation of Orientation. See [provenance](../dot8support/PROVENANCE.md). The machine proof inventory includes the ten additional frozen support files. No Mathlib adapter was used. The [analytical time estimates](../numerics/Spacing.md) use a published external separation bound for the logarithmic order only.

## Incoming evidence, SHA-256

~~~text
28dd839fda964e52886d950e0717167012527fe45e2372c072055f8f9130ea0c  2026-12-23_CNNA_TomS18_H13(1).zip
4c713d86d6e37ff3a0b607564e9d9992473a8d60939304bfc974cbe40d78c161  PAPER_E_REVIEW7_CLAUDE.md
9e23ef79f84b02ab4d079b5f7b431329d0f6bb4089e7430044ffa5b69729c3d1  PAPER_E_REVIEW7.tgz
~~~

The following records describe earlier revisions. The aggregate log filenames above now refer to Review 8.

# Author checks of the Review 7 extension

Parent a343c236. Study for independent review. The previous reports cover the parent only. See [REVIEW7.md](../REVIEW7.md) for attribution and limits.

* All 157 parent proof files were preserved byte for byte. Of 44 additions, 11 concern the four-block witness, 11 concern the clock and effect bounds, 10 concern H6 ensembles and 12 concern effects and H11 initial records. Five of the latter were compared bytewise with the supplied Dot archive. No catalogue action was taken.
* [Compiler](toolchain.log) and [build inventory](build.log). Lean 4.35.0, warnings treated as errors. All 1,176 product and 142 upstream study source pins matched. This author run reused upstream objects and previously built parent modules. It compiled the new files, checked all staged source bytes and used the documented JointStep re-export within staging. No fresh full lake build of the project is claimed. [replay.py](../replay.py) is the independent build route.
* [Axiom inspection](axioms.log) of every selected declaration gave 9,498 declarations and 2,292 theorem constants in the supplied import order. The only dependencies of these declarations on axioms were propext and Quot.sound. [Kernel replay](kernel.log) covers 201/201. No Mathlib modules or adapters. The older aggregate figures below apply to earlier revisions and the aggregate files at the links now show this run.
* [Execution](executed.log) includes 21 and 64 reference blocks and two gain controls. The new program proves bounded-search soundness and eventual success. For larger held runs we used the separate [outward interval checker](../numerics/hold_check.py), without benchmarking the Lean interpreter on that workload. The new [numerical controls](../REVIEW7.md#independent-reproduction) are external. The [184 boxes](band_7.log) and [three stopped runs](settled_7.log) were also repeated.
* The 31-page manuscript compiled twice under pdfLaTeX with no overfull boxes or unresolved references. Sections 8.16 and 10.1–10.3 are the primary review targets. The stationary extension and the seven-row ray certificate are on paper and in Python.

## Review 6 input digests (SHA-256)

~~~text
eeb5eb67e9b9ffd010b10d54c13a16a96056c516669cd1886300b335da3d337b  2026-12-23_CNNA_Dot_Review6_TomS(1).zip
394673babc91b7e10b4e9910e8fa0b091c9b46c889d4272a500021061e50dfe5  PAPER_E_REVIEW6.tgz
528eb6ea1bdbbefb7c54138b01951c75efff7c20f16eda5adc1630d066f20784  PAPER_E_REVIEW6_CLAUDE.md
~~~

## Historical record

# Author checks of the Review 5 extension

Editor Jan Seeck. OpenAI (Sol 6.x, Astra 6.3, Dot) formalization. Anthropic (Claude Opus 5.5, Fable 5.2) review team. The two reviews supplied for d9039299 do not vet the new revision. Unsealed. No catalogue event or integration.

## New sources

All 127 parent Lean files of the proof package are preserved. The 30 additions consist of ten modules in recurrence (two by Dot), ten in sweep, four in algorithm and six in completion. RotorBound and RotorVisits reuse and extend the project's earlier private chart calculations. See [REVIEW6.md](../REVIEW6.md) for proof boundaries. The aggregate inspection logs in this folder now refer to this run.

* [Build](build.log) and [toolchain](toolchain.log). Lean 4.35.0 with warnings as errors. All 1,176 product and 142 study source pins matched. Product objects, the upstream study staging directory and prior study builds were reused. The new sources were compiled against them. The final probe compared the staged source bytes with every selected input. JointStep was replaced only in the build directory by the recorded one-line re-export after comparing both sources. A full production rebuild was not attempted.
* [Axioms](axioms.log). In the combined import order, 7,571 declarations and 1,923 theorem constants for 157 modules, with only propext and Quot.sound. [Kernel replay](kernel.log) covers all 157, including both new Dot files, in sequential groups of at most 20. An overlapping preliminary run on 156 modules ended with exit −9 during one group. Only the complete final run is counted. No Mathlib is used. The [replay script](../replay.py) rebuilds in a new temporary directory.
* [Execution](executed.log). Repeated the 21- and 64-block native reference checks and the normalized gain tests. See [algorithm limitations](../algorithm/PROOF.md) for the separate quadratic H11 state calculation. [Integer certificates](onset.log) reproduce three stopped H12 checks, six oriented chord pairs and the H11 gain enclosure. These scripts and the sharper numerical bounds are outside the kernel.
* The 28-page English manuscript compiled twice with pdfLaTeX. The main new sections are 8.10, 8.12, 8.14, 8.15 and 10.1. The source of the detector program is the published paper. Post 17 supplies the authors' discussion context. The product reference was checked at manuscript page 30 of Universal quantum physics.
* The standalone pre-existing logs for older numerical tests, dependency replay and provenance are retained from the parent. Statements below under the earlier run are historical. The new logs above supersede combined count and scope figures.

## Review 5 inputs and Dot sources (SHA-256)

~~~text
6e32664a882582178827c4d72d7df5425a1ccf729b824ce10cdd1f8f4f582e3c  2026-12-23_CNNA_Dot_Review5(1).zip
5f36123c7fd97c5401e130316b7f62ee624decdf59cea106ff8f4d4df4a16f32  PAPER_E_REVIEW5.tgz
f24a9f877c75b54322e616d996eae7f0da8e03444b6b6e630dcac49bfb9df46c  PAPER_E_REVIEW5_CLAUDE.md
6f0fd3396e0db5d657ea423e680ddde49951e2438e5e7e58a3dfb8243e2c9711  DotRenewBackAction.lean
a879aac411e83299939d5eac628fc86631fca8629eaa662d3ce1ee06fce04e9e  DotWindowCounting.lean
~~~

## Review 4 follow-up recorded in d9039299

The [review parent](https://github.com/antaris82/CNNA-Research/commit/2740925a3520dceae1bdddf917c50d8f7d002646) contributed 93 unchanged proof modules. Its three earlier Dot bridges were received as files and first committed by the author of the parent. There is no assumption of a prior separate Dot commit for these files. The [previous review record](https://github.com/antaris82/CNNA-Research/blob/2740925a3520dceae1bdddf917c50d8f7d002646/knowledge/reports/PAPER_E/measurement_prototype/evidence/README.md) describes the preceding round.

| New files | Authorship and scope | Countercheck |
|---|---|---|
| 4 Tracking modules | Claude, original bytes. D0 assumes a bounded nondecreasing dose history. | [144 declarations, 26 theorem constants](ClaudeAudit.log), [kernel](ClaudeKernel.log) |
| 6 Dot gain modules | Dot, original bytes. General bound, unit-gain specialization, actual terminal energy and absence of full records. | [262 declarations, 60 theorem constants](DotAudit.log), [kernel](DotKernel.log) |
| 7 adapter modules and the CL-287 dependency | Dot. [File rename and imported candidate](../adapter/README.md). | [605 declarations including TwinMirror](AdapterAudit.log), [kernel](AdapterKernel.log) |
| 8 fixed-gain modules | OpenAI. D1, both gain ranges, mean increments, constructive barrier and conditional offset test. | [Proof map](../fixed/README.md) |
| 8 self-contact modules | OpenAI formalization of the D2 proposal with latency, finite bench, conservation and counterexample. | [Proof map](../regrowth/PROOF.md) |

### Previous author run

- Lean 4.35.0. All [1,176 project](products.tsv) and [142 study or candidate](studies.tsv) source checksums were verified locally and their Git blobs matched to the review parent. The additional CL-287 dependency is included in the 127-module count. Its SHA-256 matches the adapter pin.
- Matching production objects were reused with targeted builds for missing imports. A full catalogue build was outside this review. All 142 upstream entries were staged and built, including a one-line import adapter after checking that both JointStep source files are identical.
- [127 proof modules](build.log) compiled with warnings as errors in the study staging directory. Final source bytes were checked against this staging directory before running the probe, kernel and drivers. The [clean replay script](../replay.py) recompiles into a fresh directory. It includes every new folder and checks the dependency inventories. This author run reused the staged objects after checking their source bytes.
- [Axiom inspection](axioms.log) covered 6,312 declarations including 1,732 theorem constants in the combined import order. Only `propext` and `Quot.sound` occurred. The [module replay](kernel.log) covers all 127. The [additional replay](selected-kernel.log) covers 141 upstream studies excluding the empty adapter and 13 production imports. No Mathlib module or scalar bridge supplies a premise.
- [Lean executions](executed.log) check all six comparison bits in 21- and 64-block runs and the two normalized gain tests. The two drivers are outside the 127 proof modules. [The interval check](recheck.log) re-evaluates the old-cell and fresh-cell maps at two precision schedules. The two scripts for short chords and simultaneous completions also ran. Other unchanged historical check logs are inherited from the parent.
- [Manuscript](../CNNA_Two_Channel_Measurement_Prototype.pdf) built twice with pdfLaTeX, 23 pages. Sections 8.9–8.11 separate kernel results from the angular proof, finite calculations and H12. The reference experiment and detector-response citations are carried over from the previous draft.

### Earlier boundary superseded by Review 6

The native relation `Marking` requires witnesses identifying full and subunit projections. A universally decidable real equality predicate has not been introduced. The changing-offset inequality in `captured_shift` is proved for those witnesses. In d9039299 the finite cover and count were on paper. This extension supplies an independent native argument in RobustGap. The threshold law, prepared rotation, fresh reserves and use of the stored projection in feedback are apparatus choices. No theorem converts a full unit projection into a material click.

### Earlier inputs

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

## Review 8.1 supplement

The table above records the parent 232-module Review 8 replay, unchanged. The two new modules `PadRowwise` and `PadVariableRun` have a **separate targeted** clean build, kernel replay and 67-constant audit in [`dot8-variable`](../dot8-variable/). The 234-module whole-study replay still requires independent execution. The separate variable-gap checker and output are bound by the updated manifest.
