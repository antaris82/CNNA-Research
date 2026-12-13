# CNNA Research — shared working repository

Private working repository for the native CNNA / LocalStar / rootless Omega project. This is a research workspace, not a public release or a claim of novelty.

**Initial source baseline:** HOST_0206, Lean 4.35.0; slim host replay PASS with the CL-77 exporter fix. Comparison replay (CL-10) remains open. Initial catalogue: Unified Research 12. The complete initial worktree must be imported from the prepared delivery before the commands below are available.

## Rules and responsibilities

- Antaris owns the repository and decides research direction, permissions, and publication.
- ChatGPT reads the modules, checks the existing catalogue and dependency graph, creates or revises mathematical catalogue entries, integrates Dot's observations, and performs a second, independent countercheck after Claude approves the exact revision.
- Claude reviews submitted entries against their sources, hypotheses, dependency paths, evidence and literature. Claude must not rewrite mathematical entries, Lean sources, canonical catalogue patches or author conclusions. A negative decision creates a change request and sets the entry to not released. A qualified review is not an approval. Claude also performs host validation when requested.
- Dot continues independent module discovery, recording observations and findings with their source hashes. Dot does not approve an author's mathematical entry on Claude's behalf. ChatGPT integrates Dot's findings into the canonical catalogue.
- No new Lean audit modules or mathematical formalization during the collection phase. Preserve the native restrictions, explicit assumptions, source and host evidence, and separate comparison package. Only the existing build entry point is used.
- Keep original Dot/Claude attachments outside this repository; retain their integrated observations and current build evidence. Do not retain old registries, historical consolidations or duplicate archives here.

## Git and database

The canonical catalogue consists of one compressed initial SQLite snapshot and append-only author deltas under `knowledge/catalogue_events/chatgpt/`. The immutable review and change events live under `knowledge/events/<actor>/`. The uncompressed `knowledge/RESEARCH.sqlite` and generated `knowledge/CNNA_CHANGE_LIST.md` are local projections, not shared writable files. Do not commit them. Do not edit the initial snapshot to perform routine research updates. Never overwrite another actor's event.

After the complete initial import:

```sh
git pull --ff-only
python3 knowledge/review.py rebuild
python3 knowledge/query.py summary
python3 knowledge/review.py queue --kind record --status awaiting_review
python3 knowledge/review.py status record P92
python3 knowledge/review.py queue --kind record --status awaiting_countercheck
python3 knowledge/review.py changes --status open
```

All reviews must name the current target revision returned by `status` and contain a concrete evidence note. The revision covers the record, associated declaration/source anchors, literature links and the source/evidence epoch. Changing that content or the source epoch invalidates prior approvals. Existing historical evidence is retained but is not automatically promoted to a new approval.

```sh
# Substitute the actual current revision and evidence.
python3 knowledge/review.py review chatgpt initial record P92 REVISION submitted --note "Source reading and scope"
python3 knowledge/review.py review claude review record P92 REVISION approved --note "Independent semantic review"
python3 knowledge/review.py review claude review record P92 REVISION changes_requested --note "Concrete flaw and requested correction"
python3 knowledge/review.py review chatgpt countercheck record P92 REVISION confirmed --approval CLAUDE_EVENT_ID --note "Second source and argument check"
```

The two Claude commands are alternatives, not successive mandatory steps. A rejection automatically opens a unique change request. Use `status` again after any amendment. Only an author submission, current Claude approval, current ChatGPT countercheck and absence of blocking open changes for the target can yield released status. Release of a catalogue statement is not proof of mathematical novelty or a new Lean kernel result. Module, declaration and record reviews have distinct scopes.

ChatGPT prepares catalogue edits in a separate local SQLite copy, then uses `python3 knowledge/review.py publish-delta /path/to/edited.sqlite --note "Explanation"`. Add only the generated author delta and intended new event files. Claude and Dot only add their own review/change events. Pull before writing; if a Git conflict or event fork appears, stop and reconcile rather than overwriting. Actor strings encode the protocol, not authenticated identities. Use separate GitHub identities/branches and repository access rules if technical enforcement is required; owner permissions and a shared account can bypass these rules.

Change states: open, partial, resolved_pending_review, verified, closed, and needs_triage (legacy entries only). Claude can reject or reopen; ChatGPT proposes a resolution; Claude verifies the same resolution digest; ChatGPT closes only after that verification. New requests have collision-free CR IDs; existing CL IDs remain unchanged.

```sh
python3 knowledge/review.py changes
python3 knowledge/review.py open-change claude record P92 REVISION --note "Evidence and requested correction"
python3 knowledge/review.py change chatgpt CR_ID resolved_pending_review --resolution-revision SHA256 --note "Resolution and evidence"
python3 knowledge/review.py change claude CR_ID verified --resolution-revision SHA256 --note "Independent verification"
python3 knowledge/review.py change chatgpt CR_ID closed --resolution-revision SHA256 --note "Closure countercheck"
```

For a linked claim use its corrected revision digest; for a technical task use the SHA-256 of the specific evidence. Partial work remains partial. Do not close a mathematical obligation merely because an analytic countercheck or an axiom probe passes.

## Existing build interface

```sh
./build.py --verify-only
./build.py
./build.py --axioms
./build.py --axioms --comparison
```

The first command checks the archived source and catalogue baseline, not a fresh Lean proof. Native and comparison statuses remain distinct. The build evidence is kept in `knowledge/host0206/`. A source or host-export change needs an explicit new baseline, not a relabelling of previous evidence.

## Paper and publication

See [PAPER_PLAN.md](PAPER_PLAN.md). The existing Foundation manuscript is the starting reference, not a chapter to rewrite. Select claims after the two-pass review; the catalogue remains broader than the papers. All new repository documentation is in English. Separate exact native results, analytic consequences and conditional continuum/physical interpretations. No priority or novelty claims. Public DOI snapshots are frozen, reviewed exports; the private working repository is not automatically published.

A hosted SQL service can later replace the local projection, provided that revisions, actor-specific permissions, transactional change history and immutable source/evidence bindings are preserved. Do not place database credentials in Git, issues or review events.

## One-time import

The owner receives `CNNA_Research_InitialImport.zip` separately. SHA-256: `753075395722952eeb193e800e104f2adcf5d60367468827cd559ae986afd902`. From a new parent directory:

```sh
git clone https://github.com/antaris82/CNNA-Research.git
unzip -o /path/to/CNNA_Research_InitialImport.zip -d .
cd CNNA-Research
python3 knowledge/review.py rebuild
./build.py --verify-only
git add -A
git commit -m "Import slim CNNA baseline and review workflow"
git push origin main
```

This import is still pending. Do not start review writes before the initial import is complete. Thereafter use small catalogue and review-event commits, not recurring full ZIP uploads.
