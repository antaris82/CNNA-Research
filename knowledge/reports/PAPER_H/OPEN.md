# Open work across the series

Snapshot `b958a992e8235a604a8268c74121b111e19ee896`. [OPEN.tsv](OPEN.tsv) has one row for each of the **93 unfinished CL entries**. No request has been reclassified, reserved, accepted or closed here. All paths refer to the repository root at this pin.

## What the register actually binds

* **207 CL identifiers** comprise 114 closed, 91 open and 2 partial entries. The 91 open entries are CL-10, CL-12 and CL-115–203. The partial entries are CL-14 and CL-18. None of the 93 carries an assignee or claim ID at this pin. Count full identifiers, including suffixed historical IDs.
* **15 other change requests** comprise 14 closed and one open. The remaining `CR-claude-c0b09b0dc6cc48bd9f9b6b7bc5d28d0d` is a nonblocking child of closed CL-104 on outlet scaling, spectral measure and dilation. It is outside the CL count. Across both namespaces there are 222 entries and 94 unfinished. See `knowledge/CNNA_CHANGE_LIST.md` line 223.
* **93 profile-to-change links** are a separate count. They join 76 profiles to 71 distinct change IDs. Of the 83 `required_proof` links, 82 point to closed tasks. All 10 `open_extension` links also point to closed tasks. Only **P144 → CL-174** is both an explicit profile obligation and unfinished. Its role is `required_proof`. The remaining 92 unfinished CL entries have no such link in this projection. A paper prefix, shared source, historical mention or application is insufficient to create one.

The TSV preserves the registered description, current CL status and any explicit profile link. `paper_in_task` reads the “Paper … /” prefix of the registered description. `change_index` points to the generated reading copy. `draft_index` and `source_paths` locate the indexed material, with multiple paths separated by commas. An empty field records absence in the stated source. Only `suggested_bundle` assigns a new editorial grouping.

## Paper coverage

The profile home is the series guide’s proposed place of exposition. The task columns use the independently recorded prefix above. Counts across these two populations must never be added. In particular P144 already contributes one profile to D2 and CL-174 one open task to D2.

| Route | Object | Profiles | Released | Reassessment | Review | CL open | CL partial |
|---|---|---:|---:|---:|---:|---:|---:|
| F0 | Frozen Foundation manuscript | 0 | 0 | 0 | 0 | 0 | 0 |
| F0-A1 | Separate Foundation addendum | 2 | 2 | 0 | 0 | 0 | 0 |
| A | Rootless geometry and Response | 13 | 13 | 0 | 0 | 0 | 0 |
| B | Constructive decisions and analysis | 15 | 13 | 1 | 1 | 1 | 0 |
| C | Algebra and generated symmetries | 32 | 16 | 15 | 1 | 5 | 0 |
| D1 | Static response and spectra | 30 | 13 | 12 | 5 | 0 | 0 |
| D2 | Evolution, transport and continuum comparisons | 22 | 4 | 14 | 4 | 6 | 0 |
| E | Regional observation, control and measurement | 37 | 21 | 11 | 5 | 34 | 0 |
| F | Identity, phase, sampling and counts | 3 | 2 | 1 | 0 | 20 | 0 |
| G | QFT comparisons including the dynamics supplement | 0 | 0 | 0 | 0 | 23 | 0 |
| Z | Reproducibility artefact | 0 | 0 | 0 | 0 | 0 | 0 |
| Unassigned | Legacy tasks without a paper prefix | 0 | 0 | 0 | 0 | 2 | 2 |
| **Total** | | **154** | **84** | **54** | **16** | **91** | **2** |

The three profile columns use `release_status` values `released`, `awaiting_paper_reassessment` and `awaiting_review`. For the last 16, `paper_status` is `awaiting_catalogue_review` in 15 cases and `open_proof_obligation` for P144. All 154 show `not_peer_reviewed`. A zero records the absence of an assigned item in this census. It carries no implication of mathematical completeness.

**Source crosswalk.** `PAPER_PLAN.md` lines 11–76 and 89–101 give the architecture, evidence rules and feedback programme. `knowledge/reports/PAPER_INTERFACES.md` lines 127–134 route P01–P138 and lines 86–101 route P139–P154, once each. Lines 111–115 agree with all 66 CL-115–180 task prefixes. The two G tables in `knowledge/reports/PAPER_G/README.md` lines 150–158 and `dynamics/README.md` lines 45–58 within that directory account for nine initial tasks and fourteen follow-ups. No H profile or H task is inferred from this consolidation.

* **D1 and D2** are the two counted parts of D. The 52 profiles across them include 17 released, 26 awaiting reassessment and 9 awaiting review. All six unfinished D tasks are D2.
* **E and F** are routed by statement. The energy-weighted chain, E-W1–9 extensions and temporal and nested-detector investigations in `knowledge/reports/PAPER_E_ENERGY_WEIGHTED_CHANNELS.md` sections 13–14 are research directions. The F trace, timing and budget strands in `PAPER_PLAN.md` lines 58–66 reuse E outputs. Neither draft directories nor subheadings add task IDs. A possible future split of E has no separate allocation in the guide.
* **GF1–5** reuse CL-110–114, all closed. The submitted profiles P150–P154 route respectively to D1, E, D2, D1 and D2. Those five pending reviews are included in the 16. The same distinction applies to closed CL-99–109 and pending P139–P149.
* **Methodology and Z** span the series. CL-10 concerns the historical comparison replay. CL-12 needs the exact contribution and formal statements identified before allocation. CL-14 tracks semantic catalogue coverage and CL-18 the literature ledger. The last two remain partial. These four are unassigned in the table. Routing process work through Z is a proposal only. See `knowledge/CNNA_CHANGE_LIST.md` lines 16, 38, 61 and 105 and `knowledge/reports/LEGACY_PARTIAL_REASSESSMENT_2026-12-18.md` lines 39–50.

## Editorial proposal for a consolidated review

Each row identifies a shared mathematical test or evidence question. Use these groups to coordinate review across papers while keeping decisions at the original CL granularity. The rows partition the 93 unfinished CL identifiers. Numbers in this table are CL suffixes.

| Suggested bundle | IDs | Count | What to compare once |
|---|---|---:|---|
| Method | 10, 12, 14, 18 | 4 | Separate historical replay, statement recovery, semantic coverage and primary-source checks. |
| Read | 115–119, 123, 126 | 7 | Identify the source, positive normalization domain, conditional instrument, read and detector map. |
| Trace | 120–122, 124–125, 127–128, 132 | 8 | Fix the trace equivalence, reset, residual and carry rule before interpreting a count. |
| Sampling | 129–131, 133, 141–142, 145–146, 149, 157, 172–173, 179 | 13 | Hold the signed observable fixed and vary reference, sampling mass, dwell time and energy budget. |
| Control | 134–140, 147–148, 156, 158–163, 178 | 17 | Compare imposed intervention and autonomous evolution on the same bank, clock and resource ledger. |
| Retention | 164–171, 176–177 | 10 | Separate preparation and persistence from the limiting support test. CL-177 takes the limiting pair as data. CL-176 must justify it. |
| Modes | 150–153, 155 | 5 | Establish invariant spans, reachability and silence with the specified generators. |
| Outlet | 143–144, 154, 174–175, 180 | 6 | Identify the arm and clock before transporting a vacuum, gap or conditional population. |
| Cones | 181–182, 196–197 | 4 | Compare cone order, exterior and spine characters, and the action of repeated histories on the quotient. |
| Arm | 183–185, 190–195, 201 | 10 | Keep the global obstruction, proper corner, common domain, count, gain and real or complex time distinct. |
| Extension | 186, 198, 202–203 | 4 | Test restriction and extension of the state and flow on the actual common observables. |
| Kernels | 187–189 | 3 | Separate reflection tests on specified clocks from Haar summability and finite trace balance. |
| Causal | 199–200 | 2 | Vary the signed operator recipe separately from the admissible measures and action. |

**Practical reuse.** The 66 E/F workflow entries and 20 of the 23 G entries index Lean drafts. CL-200, CL-201 and CL-203 index analytical work, with numerical or exact checks only where documented. The other four entries are legacy tasks. The 86 entries with Lean material yield 124 direct Lean file references to **113 distinct paths** in those tables. Seven paths serve multiple tasks. Use one copy of each source and evaluate the separate statements.

| Shared source basename | CL numbers |
|---|---|
| NativeFutureComplementDraft.lean | 156, 157 |
| NativeClosedReturnDraft.lean | 159, 160, 161 |
| NativeRetentionFeedbackDraft.lean | 160, 162 |
| NativeRegionalRecordRotationDraft.lean | 164, 165, 166 |
| NativePersistentRecordFeedbackDraft.lean | 167, 169 |
| NativeSourceRecordBirthDraft.lean | 168, 169, 170, 171 |
| EscapeCharacterDraft.lean | 182, 183 |

The inventory checks file existence and the routing tables. It does not inspect transitive imports, certify statement equivalence or provide a new Lean replay. In particular, reuse of a path is evidence of a shared file only.

## Reproduction

Use the catalogue and events at the pin to regenerate the local `knowledge/RESEARCH.sqlite` via the repository workflow. Read the following projections in one snapshot. Grouping by ID before joining avoids multiplying tasks by the number of profiles.

```sql
SELECT status, count(DISTINCT id)
FROM _review_change_publication_status
WHERE id LIKE 'CL-%' GROUP BY status;

SELECT c.id, c.status, c.description, o.record_id, o.link_role
FROM _review_change_publication_status AS c
LEFT JOIN _review_paper_obligations AS o ON o.change_id = c.id
WHERE c.id LIKE 'CL-%' AND c.status IN ('open','partial')
ORDER BY CAST(substr(c.id,4) AS INTEGER), c.id;

SELECT o.link_role, c.status, count(*)
FROM _review_paper_obligations AS o
JOIN _review_change_publication_status AS c ON c.id = o.change_id
GROUP BY o.link_role, c.status;

SELECT s.release_status, s.paper_status, count(*)
FROM _review_publication_status AS s
JOIN records AS r ON r.id = s.target_id
WHERE s.target_kind = 'record' AND r.kind = 'problem_profile'
GROUP BY s.release_status, s.paper_status;
```
