# Catalogue lanes and review status (2026-12-13)

The record payload is historical evidence, not the current review state.
In particular, `records.status` and any status inside `raw_json` retain the
original producer's wording. Do not copy those labels into live workflow state
or rewrite the payload simply to display a different status.

- Mathematical profiles (`kind=problem_profile`) enter the ordinary
  ChatGPT submission / Claude review / ChatGPT countercheck process.
- Other record kinds are evidence or archive references. Unsubmitted
  references have projected release_status `archived`; this does not assert
  that an archived claim has been proved or independently reviewed.
- A legacy proof_obligation record is a historical reference, not a second
  task. The actual work queue is `_review_changes`, including linked child
  obligations. No obligations or historical records are deleted.
- Modules and anchors without explicit release decisions are
  `inventory_only`, not thousands of pending mathematical publications.
  They retain their source/kernel evidence, coverage and Dot survey status.
  Deliberate individual anchor/module submissions remain possible.
- Conflict, source_mismatch and blocking changes take precedence. Existing
  explicit submissions/reviews and release decisions are replayed unchanged.
- `_review_catalogue_records` and query.py display historical_status
  separately from current_release_status. A source-bound claim is not
  automatically a reviewed claim or a peer-reviewed publication.

This classification is a projection change only: no canonical record rows,
historical events, source epochs or review revision digests are changed.
A separate revision-binding migration is required before bulk resubmission.

## Historical locators

`archive_locators.json` binds recovered archive member paths and SHA-256 hashes to the original locator strings and, for ambiguous group TSVs, exact group IDs. The source is the locally inspected Research08 full ZIP, not a claim that the later Research09 cold archive has identical members. `python3 knowledge/query.py locators` lists unresolved/archived references and working-tree aliases; the record query shows the corresponding provenance. Missing files are not treated as retrieved merely because a historical locator exists. No semantic or review status follows from locator resolution.


## Completed-result paper gate (owner decision, 2026-12-13)

Catalogue review, formal completion and manuscript selection are separate. A reviewed mixed or analytical profile is not a completed-result paper release. The mathematical profile projection exposes `catalogue_review_status` (including `review_confirmed`), `paper_status` and `release_status`. For a mathematical profile, `released` requires a current two-pass review, exact source binding, a revision-matched `native_complete` classification in `knowledge/paper_scope.json`, complete native anchor closure, and no outstanding linked proof obligation. All unclassified or stale revisions fail closed. An analytic or unfinished profile is `open_proof_obligation` while a linked task is outstanding, or `awaiting_paper_reassessment` after closure; closure alone never changes analytical prose into a native theorem. Missing task links are `missing_proof_obligation`. Existing review events remain valid history, not paper approvals. Every unfinished assertion must have a concrete task in the Change List; link existing IDs rather than duplicating tasks. Multi-profile legacy links are resolved individually. A narrow proved subclaim of a mixed profile needs its own exact-scope reviewed record before entry into the completed-result pool. Unclaimed physical interpretations, scope exclusions and counterfactual stronger claims are not promoted to theorems or automatically converted to ill-defined proof tasks. Analytical comparisons and open research may appear only as separately identified material after explicit owner selection, never under a completed-result label. A conditional native theorem remains eligible with its hypotheses intact. Public manuscript selection and external peer review remain separate owner decisions.
