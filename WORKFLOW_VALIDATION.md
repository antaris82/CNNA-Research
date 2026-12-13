# Validation, review identity and concurrency — pilot 2026-12-13

These rules supplement all three actor workflows. No new Lean audit modules are introduced. GitHub Pages and public data publication are deferred.

## Independent axes of status

Internal AI review and technical proof verification are separate from external scholarly peer review. The SQL views _review_publication_status and _review_change_publication_status expose external_peer_review_status = not_peer_reviewed. This does not change on Lean PASS, Claude approval, ChatGPT countercheck or internal release. Do not assign external peer review without actual independent human scholarly evidence and the owner's decision. The views currently encode only the default; external publication workflow is not implemented.

The catalogue CI runs on every main push and pull request. It replays the catalogue, runs synthetic workflow regressions, requires no unresolved event fork, and executes the existing static baseline check. This is not a Lean kernel test. The CL-79 pilot has a separate targeted kernel and endpoint axiom workflow; CI is read-only and publishes temporary artifacts, not autonomous scientific approvals. Future candidate generalization and automatic integrated builds require explicit endpoint lists and validated release policy. Do not infer cache reuse from a cold successful run. Keep actual release evidence in the shared knowledge base.

## Concurrent commits

Never rebase or merge an unpublished event commit after a rejected push. Preserve any local draft or build logs outside the checkout, confirm the commit was not published, fetch origin/main and discard only your own unpublished event commit in a clean disposable checkout. Rebuild, read the current target/head and regenerate the intended decision if still warranted. A connector writer must compare-and-swap against the inspected head, not blindly append stale events. Never force-push or remove a published event. Prefer serialized submissions or protected, up-to-date pull requests when the owner's GitHub plan and settings permit. A push-triggered CI check detects errors after a direct push; it does not itself enforce branch protection.

Published sibling forks are now quarantined per review/change stream and their dependent events. They remain in immutable history; affected targets are conflict and cannot release. A fork in the Dot worker chain blocks further Dot worker events until repaired, not all other review streams. The catalogue author-delta chain, malformed input, missing non-quarantined references and other consistency failures remain fail-closed. No arbitrary fork is silently resolved.

Inspect:
```sh
python3 knowledge/review.py rebuild
python3 knowledge/review.py conflicts
python3 knowledge/review.py conflicts --assert-clear
```
For a published fork, ChatGPT coordinates with the responsible actor. The actor supplies a fresh schema-1 replacement event JSON for the same slot (new 32-hex id, actual actor, note, state, exact target revision/change and predecessor; include approval/submission/worker_previous/claim_id fields when applicable). The replacement must be a non-releasing decision, e.g. a Claude partial review or a Dot partial attempt. Do not impersonate an actor or auto-select an approval. Run:
```sh
python3 knowledge/review.py repair-conflict CONFLICT_ID /path/to/replacement.json --note "Independent reconciliation and why both competing branches are discarded"
```
Commit the generated repair descriptor and new event together. The original competing heads and causal descendants remain archived but are not replayed. Re-review normally before any release. This repair has been tested on synthetic competing review decisions; complex compound forks and real multi-actor repair still need operational validation.

## Scoped native identity (v2, initial rollout)

Native declaration identities use exact anchor content plus the native host export's transitive type/value dependency fingerprint. Strongly connected components make it deterministic for cyclic kernel dependencies; exported external names are tied to the pinned toolchain/configuration. It uses Lean expression hashes and dependency metadata, not a cryptographic proof-term equality oracle. Current source and host hashes must still match. No inference of semantic equivalence solely from a hash.

A record can explicitly opt into anchor_closure_v2 in review_scopes.json or raw_json.revision_scope if its **entire reviewed scope** is bound by the linked native anchors, statement and literature. P92 is the first migrated profile: its legacy review revision is retained only while the exact computed v2 fingerprint is unchanged. Other records, modules, comparison anchors and incomplete bindings remain conservative global-v1. Author must classify the scope before subsequent approvals; global inventory/absence claims require global binding. The 108 original first-pass records remain visible at the unchanged source baseline. Do not claim all historical approvals or all profiles have been migrated.

An additive integration needs a fresh actual native environment export, exact source diff proving existing declaration text unchanged, and comparison of old/new kernel rows. Update module_queue, affected anchors/provenance and BASELINE host hashes consistently through canonical author deltas; preserve the immutable compressed catalogue and delta-chain base digest. build.py --verify-only now checks the replayed inventory. Do not label old auxiliary decl_meta/premises as freshly exported. For non-additive changes with insufficient declaration equivalence evidence, increment review_scopes.json generation conservatively; this invalidates scoped approvals. Full source-baseline migration has not yet been executed against a new host build. Synthetic graph tests cover stable addition and changed dependency identity. Coordinate migration with Dot: pending candidates still bind their exact previous baseline, and must be revalidated rather than relabelled.

## Throughput

Initial WIP cap: three candidates in candidate_ready, candidate_verified or candidate_accepted. The CLI refuses a new Dot claim at that limit; existing reserved work may finish. This is a workflow guard, not authenticated server-side authorization. Prioritize review and integration over accumulating candidates. On a stale/empty queue, do not claim new work. The P92 status output now shows linked obligations such as CL-74 even when nonblocking for the narrower analytical record.
