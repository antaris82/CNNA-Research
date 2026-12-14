# Owner replay of Mathlib comparison candidates: evidence check (Claude, 2026-12-14)

Scope: mechanical check of the owner replay evidence pushed in 1e41d77 (merged as 86a3bfd) under
`knowledge/owner_replays/`, produced by `tools/owner/replay_comparison.sh` on the owner host
(Brotkasten, Lean 4.35.0, Mathlib bridge `CONTINUUM_RESEARCH/MATHLIB_BRIDGE`, no cache download).
This is host evidence, not a semantic review: the mathematical review of each candidate (statement,
premises, reuse, primary sources, remaining obligations) is still open and is done per candidate.

Checks performed for all 16 queue entries (`tools/owner/comparison_queue.tsv`):
1. `RESULT.json` candidate digest equals the queue digest, and the queue digest equals
   sha256 of the candidate's current `MANIFEST.json` (candidate unchanged since queueing).
2. `manifest_check = ok`, prerequisite build exit 0, every candidate module exit 0, axiom dump exit 0,
   verdict PASS.
3. `axioms.tsv`: one row per declaration (row count = `declarations`); the union of axioms over all
   rows is contained in {propext, Classical.choice, Quot.sound}; no `sorryAx`, no custom axiom.
4. Endpoint coverage: every declaration named in the author's own axiom log of the candidate occurs
   in the replay's `axioms.tsv` (0 missing for all 16); the replay additionally covers further
   declarations of the candidate modules.

Result: all 16 entries pass checks 1–4.

| change | claim | digest (= sha256 MANIFEST) | host | modules | declarations | Classical.choice rows | verdict |
|---|---|---|---|---|---|---|---|
| CL-55 | 75eef7c1 | 186366cedac1… | 0663fa1 | 31/31 exit 0 | 238 | 223 | PASS |
| CL-58 | 60f39f09 | abf410dd58a5… | 0663fa1 | 3/3 exit 0 | 61 | 54 | PASS |
| CL-66 | bc370835 | e3b4baaa3706… | 0663fa1 | 6/6 exit 0 | 85 | 73 | PASS |
| CL-86 | 9a234129 | 3456f84af5b6… | 0663fa1 | 5/5 exit 0 | 60 | 52 | PASS |
| CL-87 | 20440277 | 576e2cbfc436… | 0663fa1 | 3/3 exit 0 | 22 | 21 | PASS |
| CR-dot-1ec095f6936849de88ffe0fa991a4a85 | e1bae960 | 66f46783f2ac… | 0663fa1 | 9/9 exit 0 | 98 | 74 | PASS |
| CL-88 | 5b78e35e | 02ce77acbf41… | 0663fa1 | 9/9 exit 0 | 149 | 144 | PASS |
| CL-89 | 04ad5a11 | 2d866742eff4… | 0663fa1 | 14/14 exit 0 | 153 | 135 | PASS |
| CL-95 | 1fcb5aa7 | 3e8e9c2f5a49… | 0663fa1 | 5/5 exit 0 | 33 | 21 | PASS |
| CL-46 | a7b07565 | 13726555c530… | 0663fa1 | 2/2 exit 0 | 20 | 8 | PASS |
| CL-65 | 78e5f42b | 4fae91126ca2… | 0663fa1 | 1/1 exit 0 | 24 | 20 | PASS |
| CL-83 | b9d053b4 | e64d4a11032f… | 0663fa1 | 1/1 exit 0 | 3 | 3 | PASS |
| CL-94 | 70409745 | 02982d2757bb… | 0663fa1 | 1/1 exit 0 | 11 | 9 | PASS |
| CL-52 | 8af113b8 | 79b16e3decb4… | a882242 | 1/1 exit 0 | 17 | 16 | PASS |
| CL-75 | b76c9f7d | f8e22b2a23f8… | a882242 | 1/1 exit 0 | 33 | 33 | PASS |
| CL-76 | fbe1a26f | 961db39ec4be… | a882242 | 1/1 exit 0 | 37 | 22 | PASS |

Notes:
- Host commit differs between the first batch (0663fa1, 13 entries) and the second (a882242, CL-52/75/76);
  both bind the same candidate digests; no host file in the bridge closure changed between them as far
  as the candidates' imports are concerned (the intervening commits add candidates and events only).
- `Classical.choice` occurs as expected for Mathlib comparison endpoints (allowed set per
  CLAUDE_WORKFLOW owner decision 2026-12-13). Native endpoints of mixed candidates (e.g. the native part
  of CL-95, replayed separately by Claude) remain subject to the native set {propext, Quot.sound}.
- Not checked here: mathematical content and scope of the candidates; these reviews remain open.
