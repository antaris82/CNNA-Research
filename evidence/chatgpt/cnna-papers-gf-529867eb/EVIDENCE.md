# Verification scope

**Source revision** [529867eb90b86d138fa521cac4fa9cb3beb2542d](https://github.com/antaris82/CNNA-Research/tree/529867eb90b86d138fa521cac4fa9cb3beb2542d) · Lean 4.35.0 · native route without Mathlib. The comparison project is outside the proof dependencies of these articles.

## Claims, declarations and modules

| Population | Distinct declarations | Ordinary imports | GF2 alternative proof | GF5 reduced dependency |
|---|---:|---:|---:|---:|
| GF-R | 250 | 250 | 0 | 0 |
| GF-B | 272 | 231 | 16 | 25 |
| Union of article anchors | 516 | 475 | 16 | 25 |
| All file-level GF1–GF5 definitions, structures and theorems in the inventory | 205 | 164 | 16 | 25 |
| Union with inventory | 609 | 562 | 16 | 31 |

The articles share six declarations. The catalogue links 22 distinct anchors to the five released profiles and every one occurs in the article index. The inventory covers 16 integrated GF modules and excludes compiler-generated declarations. The two articles cite 361 declarations from 71 integrated modules and 155 from 31 modules of an open candidate. We followed the complete local import graph of the cited modules, 1,620 integrated files and 59 candidate files. The wider candidate inventory has 74 Lean files. The coverage claim concerns these identified arguments and dependencies. It does not assert that every theorem in the project is discussed.

- [Source groups](checks/anchors.tsv) give file digests, names, statement excerpts and individual ranges. A PDF link covers the enclosing range for one group, which can include intervening lines. The exact names and Lean types take precedence over a prose condensation.
- [Core inventory](checks/core.tsv), [profile links](checks/profile_links.tsv), [profiles](checks/profiles.tsv), [changes](checks/changes.tsv) and [18 integration records](checks/receipts.tsv) separate formal scope, catalogue status and historical host evidence. There are 198 verified file bindings across these records, including repeated paths.
- [Imports](checks/imports.tsv) and [candidate inventory](checks/research.tsv) distinguish cited and transitive files. The native source graph never imports the candidate. A release rating for a single profile cannot be transferred to a broader text. In particular P165 is released while P93 is awaiting paper reassessment.
- [Kernel routes](checks/kernel.tsv), [declaration checks](checks/theorems.tsv), [raw replay](checks/lean-replay.txt) and [totals](checks/lean-summary.json) identify the actual checks. The final column of the declaration table locates the axiom line in the replay. The code used a single Lean thread, warnings as errors, and a mixture of local builds and existing compiled objects matched to source bytes. Imported objects did not all undergo a fresh build. The checked modules were replayed with leanchecker. Each of the 609 targets was tested with both a type query and an axiom query. No axiom outside propext and Quot.sound was reported. The 19 axiom-free targets are included in this count.
- [Manuscript inputs](checks/manuscripts.tsv) record Git blob identities of the compared texts. [Cross-paper links](checks/series.tsv) pinpoint the relevant passages. [PDF checks](checks/typesetting.json) bind the two TeX and PDF pairs. Both outputs were visually inspected, and the 112 source URLs in the PDFs were matched to the computed ranges.

## Two interrupted original paths

The original local compiler processes for Phase3_0214.CL111Comparison and Phase3_0139.DiagonalReadout repeatedly ended under signal 9. That signal alone does not establish a mathematical failure or a particular resource cause. Prior integrated host evidence is separate from the local run.

1. For CL111Comparison the algebraic reproduction keeps the original import, statement, and every other declaration. Only the proof of c111_ensemble_mismatch changes. The single kernel reduction is replaced by a sequence of ring identities. All 16 declarations are classified under the reproduced module even though 15 proofs or definitions are unchanged. See [substitution](slice2.py), [local output](checks/algebra.log) and [original sealed candidate comparison](checks/original-gf2.json). The original candidate body agrees with the integrated body after import and provenance lines. The original host axiom lines are historical data.
2. The GF5 path reaches DiagonalReadout through ChannelStep. The reproduction extracts the three needed transport theorems from ChannelStep, imports their prerequisites explicitly, and changes one import in GenesisMassTransport. CL114Ritz and CL114Filter are byte-identical to their source files. The three target modules are counted together with the reduced path. The temporary transport module is an additional dependency outside the count of 102. See [reproduction](slice5.py) and [log](checks/isolated.log).

The ordinary path succeeded for 98 modules, including all 31 cited draft modules. The other four passed with the changes described above. A fully unmodified host run and independent review remain outstanding. The reproduction scripts write only to separate working directories. No substitute proof or change of import is proposed as an integrated edit.

## Catalogue and evidence

The local author run unpacked the canonical database, applied all 116 catalogue deltas and replayed all 2,412 events. A fresh full identity computation was interrupted. The fallback reused the source identities of d78726ea42cc091791aaee126b2063b10414bc37 after checking the exact Git difference of one Dot event, agreement of all 70 canonical tables, all prior event payloads and all registered source hashes. The profile status and identity tables agree after the event. SQLite integrity passed, with zero recorded conflicts. The host review should run the full canonical computation independently.

[check.py](check.py) validates a projected database at the exact baseline. It compares all 3,427 native and 719 comparison source digests, checks the event payloads, catalogue predecessor chain and 198 receipt bindings, and resolves integrated declarations in the exported environments. For registered anchors it matches the module, digest, declaration position and exported type and value hashes. It also checks the cited files for unapproved proof placeholders and direct comparison imports. A hash comparison against a recorded export is not a new export. The launch script for a clean run is in [DOT.md](DOT.md). No generated catalogue is included.

## Mathematical status

The calculations about the loaded meter in GF-R §12 use real-series arguments from the [feedback note](https://github.com/antaris82/CNNA-Research/blob/529867eb90b86d138fa521cac4fa9cb3beb2542d/candidates/CR-chatgpt-0b25114c288743cb8e069f09fec94356/72959abf512d4fa8854b0b30c6661a2d/GF_FEEDBACK.md). The general weighted-family proof assumes a full class of permitted inlets. GF-B §§3–4 add a specified variational model and ordinary real flow. GF-B §12 is an analytical finite comparison under explicit matching operations. The exact finite calculations neither prove an infinite limit nor establish a selection mechanism.

[controls.py](controls.py) performed 25,137 finite assertions with exact rational arithmetic. The [counts](checks/controls.json) include 216 ordered matching products and exact slot and edge cases. They are counts of assertions, not independent samples. [recheck.py](recheck.py) separately repeated all six existing controls against their saved outputs byte for byte. [Replication results](checks/replications.json) record the file hashes and output. Repetition of an author's tests supplies reproducibility, not independent review.
