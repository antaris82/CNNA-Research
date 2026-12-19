## Statement and scope

CL-14 coverage pass for native integration batch 7 (CL-215–218). Read-only audit and proposed result crosswalk, not an integration counter-review, independent acceptance, or paper release. Input main e11744e60d0fd874f67ab78188a2db9e5c047644; replay at its event-only child ba278fd31248a7d111884ac8c4aae1e987c6a033, tree 5de27ff367576a4d0db6580f669163e0ba736093. The integrated source commit is b59559d3bd6bd61af83d3bd37cbbd25242d533ba. Existing workflow still shows all four integrations as resolved_pending_review and CL-219 as open.

## Reuse and dependencies

The replayed module_queue, anchors, _review_identity, _review_status, _review_changes, record_anchor_links, and dot_declaration_coverage tables were queried read-only. Receipts and the batch manifest identify the 26-module scope; Git and source SHA-256 bind each file. The previous legacy reassessment was an older 3,339-module snapshot, not an assessment of this batch. The current projection has 3,365 modules (2,646 native, 719 comparison), 6,547 native anchors and 2,208 comparison anchors. The module coverage status and prior Dot declaration coverage are queried separately; no inference from the number of constants to the number of independent results.

## Derivation and countercheck

All 26 modules were present at their exact Git source and recorded SHA-256. All 497 anchors matched their source slices up to exterior whitespace, had stored statement/type/value metadata, and had complete native_kernel_closure identity. That is catalogue and source evidence, not a fresh verification of the Lean proof or of the prior host axiom export. 318 of the 497 were recorded as theorem; the remainder include definitions and generated constructors/recursors. All 497 were inventory_only, none had a record_anchor_links association, and none of the 26 modules had a prior declaration-level Dot review row. All 26 retain PARTIAL_REFERENCES and semantic_complete=false. The whole catalogue still has no semantic_complete=true module. See modules.tsv and audit.log.

Countercheck against misleading inheritance: the receipts refer to P56 (CL-215 and CL-218), P72 (CL-216), and P51 (CL-217). These records have their own older anchor sets; none contains a direct anchor from the corresponding batch. P56's current release is real but belongs to its own projection-memory result. In particular it does not release the new four-coordinate polynomial. P51 and P72 are awaiting paper reassessment. Thus treating a receipt's related-record field as either a record-to-anchor link or inherited paper approval gives a false positive; receipt_profiles.tsv makes the distinction reproducible.

Twenty selected statements have an explicit mathematical scope disposition in anchors_selected.tsv. They are a start, not a semantic review of the other 477 anchors. The entries most useful for manuscript selection are:

| Scope proposal (not a new record) | Exact result and limitation | Existing profile use |
|---|---|---|
| CL-215, fixed projective reconstruction | Existence iff coherence **after** a cofinal Track with representatives and an explicit tail modulus is supplied. The energy certificate version still needs a representative family. Composition iff regional compatibility and the common-tick equality hold under stated hypotheses; neither supplies a physical tick law. | P56 is related projection background only. |
| CL-216, dense completion and stability | Cross-bounds plus the packet cover give the unique sequentially continuous stable extension; fixed actual Response preserves sampling error under iteration. Variable maps require a bound on the sum of step discrepancies; the affine translation control has exact squared drift proportional to n². | P72 remains fixed modal dynamics, not this extension or stability theorem. |
| CL-217, three different prediction conditions | A common sign characterizes global realization of all pairing-preserving regional actions. Divisibility then forces the identity. For the actual adjacent pair, any positive stride fails to factor through the original projection; total energy does not repair it. Two successive original projections nevertheless determine the entire fixed-pair projected history. | P51 covers a different finite history factorization through crossed probes; cite as a comparison, not equivalence. |
| CL-218, strict three-width actual word | Injective marked 4-coordinate restriction, exact matrix/shifted polynomial and one first overlap-loss formula. The scalar positivity/discriminant theorem has separate parameter hypotheses; do not promote it to a full ambient spectrum or a classical limit. The crossing-span and kernel results from the CL-219 dependencies are supporting results, not discharge of CL-219. | P56 supplies a vocabulary for projection memory, not the matrix or polynomial result. |

## Primary sources

Read the exact integrated Lean declaration ranges listed in anchors_selected.tsv and the stated hypotheses in their enclosing modules at b59559d3bd6bd61af83d3bd37cbbd25242d533ba. The batch manifest is https://github.com/antaris82/CNNA-Research/blob/e11744e60d0fd874f67ab78188a2db9e5c047644/knowledge/integrations/batch7-cl215-cl218/INTEGRATION.json . The original coverage protocol is knowledge/reports/Audit02_README.md; the historical time cut is knowledge/reports/LEGACY_PARTIAL_REASSESSMENT_2026-12-18.md. These are project primary sources for custody, exact statements, and coverage. External priority and novelty were not assessed in this catalogue pass; no literature conclusion is made.

## Implementation and build evidence

Run at the exact replay commit with `python3 knowledge/review.py rebuild`, `python3 knowledge/review.py conflicts --assert-clear`, then `python3 /path/to/this/candidate/audit.py /existing/output/directory`. audit.log and the three TSVs come from the successful run after the exact reservation gate. The parser fails if the pinned Git commit or tree, a module's source hash, declaration range, label/digest join or selected endpoint's kind is invalid. All 497 source ranges matched in this run; statement reading was deliberately limited to the scoped anchors named above. No Lean source changed and no Lean build or kernel audit was run for CL-14. Existing integration host evidence is not relabelled as evidence produced here.

## Result and remaining obligations

Partial CL-14. We now have a revision-bound batch inventory and a precise crosswalk for the selected statements. The new Paper H results need actual scoped records and record-anchor links, then the existing independent review and paper gate. The rest of the batch and the broader semantic-coverage queue remain open. No new proof obligation: the missing records and classifications are catalogue work already covered by CL-14. No status change for any integrated scientific entry or older profile is proposed.

## Integration and paper placement

Send the scoped crosswalk to the catalogue role as input to distinct Paper H records. Do not copy P56's release or edit P51, P56, P72 just to make the receipt names match. Treat each proposed scope and each primary anchor separately, including the comparison-vs-actual distinctions and CL-219 support provenance. CL-14 itself remains ongoing; no new registered module, inventory overlay, catalogue event, or paper approval.
