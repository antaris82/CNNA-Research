# Verification scope

Editor Jan Seeck. Formalization team OpenAI (Sol 6.x, Astra 6.3, Dot). Review team Anthropic (Claude Opus 5.5, Fable 5.2). This extension has author-side checks. External review of the extension is pending. No catalogue event, integration or reviewer signature is implied.

## Source boundary

[Parent d7bb6180](https://github.com/antaris82/CNNA-Research/commit/d7bb61803fc3b438d7864383bb67e56a498cb678) contains the preceding 58 proof modules. They are unchanged. The source files in dot/ are the three received bridge modules by Dot, unchanged. The further proofs bind their outputs to stored current-state readings, add an active element and its controls, and implement executable finite comparisons.

| Input reviewed for this revision | SHA-256 |
|---|---|
| PAPER_E_REVIEW3_CLAUDE.md | 713bb7fa81748b79e2b4de13dc8eaa646dd6e13f2faf819c58c76813fce09397 |
| PAPER_E_REVIEW3.tgz | 428d469f35d101a9afd676d9783f6f114844a5579113f054aad5233e3ba51c14 |
| 2026-12-23_CNNA_Dot_PaperE_Bruecken(1).zip | dbaa3295edd8e01f339afb6cd22edb459f323df51694a4596dac10dc5dca9143 |

Review 3 covered the 25 additions to the parent and eight dependencies. It included kernel replay, selected theorem statements, calculations and source checks. It was not a line-by-line audit of all proofs. The author's prior totals differed by one generated theorem from that reviewer’s totals. This directory reports what the current environment probe counted with the current imports, including generated declarations.

## What was rerun

- All 1,313 upstream sources were compared with the parent Git tree. The 1,171 project files and 142 study or candidate files are pinned in [products.tsv](products.tsv) and [studies.tsv](studies.tsv). Six candidate modules come from CL-291, including CellLinear.
- A product object cache and targeted builds supplied the production imports. All 142 upstream study entries were compiled in an isolated staging directory with warnings as errors. After byte comparison only the duplicate JointStep was replaced there by the one-line import of Phase3_0261.CL288JointStep. The [upstream log](upstream-order.log) lists successful modules in the final dependency ordering.
- The [93 proof modules](build.log) include 35 additions. The staged build was extended as proofs were added. Final source bytes were checked against the staged inputs. The supplied [replay](../replay.py) uses a fresh temporary directory by default. [All 93 modules](kernel.log) were replayed in the final run. [Twenty selected dependencies](selected-kernel.log) also passed. No cold build of all production modules or repository-wide kernel replay is claimed.
- [Axiom inspection](axioms.log) scanned 4,624 declarations, 1,243 of them theorem constants. Only propext and Quot.sound occurred. No mathematical file imports Mathlib or uses placeholders, native_decide or Classical. The two command-line drivers and the environment probe are separate from that proof graph.
- [Actual Lean output](contacts.csv) was byte-compared with the sample. The [execution log](executed.log) covers two runs, six bits per row, integer checks of both amplitudes and the normalized gain tests. See [check_window.log](check_window.log) and [check_active.log](check_active.log) for independent reduced-coordinate calculations. Other numerical logs document preceding stages and were retained unchanged.

## Review 3 follow-up

| Point | Where to verify |
|---|---|
| P1 | Sections 8.4 and 8.6 distinguish the reference writer from the ballistic run. The two-sided calibration replaces the dispersive calibration for the new result. CoupledRange.blind_left checks the discarded point input. |
| P2 | Section 8.4 confines necessity of the projection criterion to H8. Group delay and vacuum travel are different. |
| P3 | Section 10 uses the bounds on all density operators and cites the authors’ Theorem 1. |
| P4 | The abstract asserts only conditional agreement of interval signs under H8 and H9. |
| P5 | Section 11.2 records the scope of review. Section 9.1 on printed page 30 of [Universal quantum physics](https://arnold-neumaier.at/ms/univQP.pdf) contains both the commuting product formula and the Grangier comparison. |

The input report and transferred archive are identified by their hashes for provenance. A new review should start from the tracked code and build artifacts.
