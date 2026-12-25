# Paper A–H: source-bound research glossary and crosswalk

Owner request, 2026-12-25. Initial planning baseline `3c2bc9ec32a36b62164d07fce1dc75ee4bca0c9b`. This is a **task index, not reviewed glossary content**. Individual claims must be checked at the canonical source revision when each block is undertaken; later publication must preserve that exact evidence and record any intervening source changes.

## Working order and actors

- Dot and Claude: reserve one eligible block through the existing canonical workflow; resume any existing claim first. Prefer Dot for native source discovery, Claude for independent semantic and manuscript cross-review. If Claude authors a block, Dot or another non-author independently reviews it. Never review one's own result, change another actor's reservation, bypass integration review, or create a release from this index. The editor decides paper selection.
- Read `PAPER_PLAN.md`, `knowledge/reports/PAPER_INTERFACES.md`, the actual available paper draft/descriptions and current catalogue/review projections, including paper-scope classifications **read-only**. Include A, B, C, D1, D2, E, F, G and H; F0 only at its actual cited interface. Report missing drafts or inaccessible material, not fabricated manuscript sections. Review the current code, not just historical summaries or matching filenames.
- Work keyword by keyword. Start with the seeds in each CL entry, expand by synonyms and actual declarations (including differently named concepts), inspect the relevant import DAG and reverse dependencies, distinguish definitions from proofs, check strongest counterexamples and exact assumptions. Require both forward links (construction → uses) and reverse links (paper claim → source). Cross-reference another block for shared claims instead of duplicating them. An import or text hit alone is not coverage.
- Use native sources first; segregate Mathlib comparison, historical or unsealed drafts, candidate-ready/accepted-but-not-integrated items, integrated results, incomplete or analytic deductions and physical hypotheses. Record exact current review/release status independently of mathematical truth. No new proof or Lean module is demanded merely to complete the editorial work. Use the existing `no_lean_change` route only for genuinely documented existing results; do not use it to close a missing mathematical obligation. Link an already open CL/CR or propose a precise new obligation only when source search shows no equivalent.
- Deliver the reviewed block by the regular candidate/integration route at `knowledge/reports/PAPER_GLOSSARY/CL-<number>.md` (and optional machine-readable crosswalk TSV); keep the actual candidate in its claim directory before acceptance. No direct writes to main and no automatic changes to governed `paper_scope.json`, prior releases or manuscript selection. If changing a description needs an authored draft correction, prepare an exact source-bound proposal for the editor and use the applicable review gate.

## Required shape of each keyword block

1. Canonical term (German/English aliases, Lean names and overloaded meanings), concise definition and scope; state what is *not* identified.
2. Construction chain: primitive → intermediate → endpoint. For each endpoint give full Lean declaration name/signature, exact repo path and line range, source commit and file SHA-256, native/comparison layer, carrier/arity/mark/domain/quantifiers, all substantive hypotheses and conclusion. Name exact cross-carrier maps rather than assuming identical carriers.
3. Relations to other glossary entries, upstream dependencies and downstream users (module/FQN, use and condition). Classify each link as exact derivation, equivalence, embedding, conditional bridge, analogy or unresolved.
4. Paper crosswalk: each relevant A–H description with actual path/section or catalogue statement, construction's home paper and each reuse, current wording, claim-level judgment (`MATCH`, `QUALIFY`, `MISSING_IN_PAPER`, `OVERCLAIM`, `OPEN`, `UNAVAILABLE`), proposed exact replacement/addition if needed. Explicitly list unaffected/missing paper descriptions; no invented locators.
5. Strongest counterexample, scope or selection/limit obstruction; existing CL/CR IDs for open questions. Record whether a claimed statement is formally proven, only analytic, tested numerically, conditional, open or refuted. Separate candidate acceptance, integration/closed and paper release; record available source/kernel/axiom evidence, toolchain and exact validation performed. Never assert a replay not done.
6. Independent review checklist: search coverage (queries and relevant paths inspected, exclusions), exact statement and hypotheses, cross-paper contradictions, no silent premise/meaning changes, conclusions and actionable correction diffs. The independent reviewer records disagreements and signature-bound evidence; new mathematics follows the normal proof workflow.

The glossary should be a navigational index of the actual construction and dependency architecture, not a general physics dictionary or an archive of authority claims. `CL-370` reconciles the final crosswalk and checks substantive coverage across A–H; an absent or open block remains visibly unresolved.

## Keyword queue

All rows below are initial **open** editorial tasks, not results, closure or paper approval. Status must always be replayed from the catalogue.

| CL | Keyword | Candidate home and affected papers (initial navigation, to verify) |
|---|---|---|
| CL-334 | Lorentz structure / Lorentzstruktur | C; D2, E, G, H |
| CL-335 | Clifford algebra / Clifford | C; A, D2, E, G, H |
| CL-336 | Lie algebra / Lie-Algebra | C; A, D2, G, H |
| CL-337 | Complex structure / komplexe Struktur | C; A, D2, E, F, G, H |
| CL-338 | Algebras / algebraische Strukturen | A/C; B, D1, D2, E, G |
| CL-339 | Local / lokal | A; C, D1, D2, E, F, G, H |
| CL-340 | Global / global | A; C, D1, D2, E, F, G, H |
| CL-341 | Star / Sterne | A; C, D1, D2, E, H |
| CL-342 | Dimension / Dimensionen, Aritaet | A/C/H; D1, D2, E, G |
| CL-343 | Omega / Baum, Geometrie, Topologie | A; B, C, D1, H |
| CL-344 | Numbers / Zahlen, Skalare, Arithmetik | A (F0 interface); B, C, D1, H |
| CL-345 | Logic / konstruktive Logik | B; A, D1, E, F, G, H |
| CL-346 | Completion / Analysis, Grenzwerte | B/A; D1, D2, E, G, H |
| CL-347 | Response / DtN, Green, Schur | A/D1; C, D2, E, G, H |
| CL-348 | Energy / Energie, Fluss, Bilanz | D1/D2; A, C, E, F, G, H |
| CL-349 | Spectrum / Haar, Wavelets, Spektren | D1; B, C, D2, E, G, H |
| CL-350 | Hilbert space / Skalarprodukt, Operatoren | A/D1/D2; B, C, E, G, H |
| CL-351 | Rotation / Symmetrien, Gruppen | C; D2, E, G, H |
| CL-352 | Holonomy / Transport, Zusammenhang | C/D2; A, E, F, H |
| CL-353 | Quaternion / Quaternionen | C; A, D2, E, H |
| CL-354 | Octonion / Zorn, Oktonionen | C; A, D2, H |
| CL-355 | Spin / Spinoren | C; D2, E, G, H |
| CL-356 | Causality / Lichtkegel, Kausalitaet | D2/H; A, C, E, G |
| CL-357 | Time / Zeit, Takte, zwei Zeiten | D2/F/H; A, C, E, G |
| CL-358 | Dynamics / Dynamik, Generatoren | D2; A, C, E, F, G, H |
| CL-359 | Hamiltonian / Lagrangian, Oszillator | D2/H; C, E, F, G |
| CL-360 | Motion / Bewegung, Impuls, Masse | H/D2; C, E, G |
| CL-361 | Scaling / Skalen, Kontinuum, Grenzregime | H/D2; A, B, D1, E, G |
| CL-362 | Operator algebra / Operatoralgebren, Zustaende | G/E; A, C, D1, D2 |
| CL-363 | Measurement / Messung, Detektor, Register | E; B, D2, F, G, H |
| CL-364 | Born rule / Wahrscheinlichkeit, Frequenzen | E/F; B, G, H |
| CL-365 | Phase / relative Phase, Identitaet, Zaehlung | F; C, D2, E, H |
| CL-366 | Coherence / Interferenz, Dekohaerenz | E/D2; C, F, G, H |
| CL-367 | Photons / Polarisation, Helizitaet | E/H; C, D2, F, G |
| CL-368 | QFT / Felder, Quantenfeldtheorie | G; A, C, D2, E, F, H |
| CL-369 | Vacuum / Vakuum, KMS, Thermik | G/D2; A, B, D1, H |
| CL-370 | Series crosswalk / Gesamtglossar und Paper A-H | A–H (D1/D2 included; F0 interface only) |
