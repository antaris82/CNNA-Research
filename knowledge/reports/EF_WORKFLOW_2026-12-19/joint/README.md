# Joint import of the new E/F and bridge drafts

Lean 4.35.0 accepted **92 native drafts in one environment**. The [source list](sources.tsv) gives SHA-256 digests in import order. It comprises 71 PHASE-BORN drafts including CL-178, 13 handoff drafts for CL-115–126, five D2 bridge drafts, two follow-ups to the legacy review and the CL-179 budget draft. The two PHASE-BORN comparison sources and the older drafts at `fcfa0ab` are outside this run.

The [census](result.json) covers all 5,543 declarations originating in those modules, including generated and private constants. Of these, 3,443 use no axioms, 416 use only `Quot.sound`, 18 only `propext`, and 1,666 use both. No joint import collision or additional axiom appeared. The [probe](check.lean.txt) rejects any other axiom. The census digest covers the sorted output with module, constant, internal-name flag and collected axioms, followed by the total.

This check used existing objects from the individual builds with source hashes checked against the corresponding build inputs or replay manifests. It tests joint loading and axiom dependencies. A package integration can change module names and imports, so repeat the test on the final layout. This check grants no release or independent review.

## Reproduction

Run at repository root with the pinned native dependencies built, including their compiler sidecar files. [The driver](verify.py) checks the source hashes, rebuilds all listed drafts in a fresh external temporary directory and compares the joint census. No production module is added.

```sh
lake env python3 -B knowledge/reports/EF_WORKFLOW_2026-12-19/joint/verify.py
```
