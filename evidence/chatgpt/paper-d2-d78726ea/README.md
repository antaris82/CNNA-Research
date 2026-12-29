# Paper D2 • Reversible Steps and Regional Memory

Review draft dated 29 December 2026. Editor Jan Seeck. Manuscript and source checks by OpenAI ChatGPT. Independent review by Dot and Claude is pending.

[Read the paper](CNNA_Paper_D2_EN.pdf) · [TeX source](CNNA_Paper_D2_EN.tex) · [Review questions and release boundaries](REVIEW.md) · [Claim index](checks/claims.tsv) · [Local module results](checks/modules_local.tsv)

The English paper follows the typography of the series. Each section occupies one page in the supplied edition. The front page poses the return problem. Sections 2–5 treat wave and heat evolution. Sections 6–9 test which cuts predict a return. Sections 10–13 construct a driven store and a propagating contact. Sections 14–20 compare reduction, averaging, clocks, an oscillator core and a loaded exchange. Section 21 pins both A manuscripts, the frozen Foundation, the full D1 and E R2. The discussion of relations between papers uses the named editions in [editions.tsv](checks/editions.tsv).

## Evidence at the source revision

All Lean paths refer to [d78726ea42cc091791aaee126b2063b10414bc37](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37). Its Git tree is 39a693c56265b7ee80cfcb910c48dc62fe797dbe. This is a separate review package. It changes no production code, paper status, reviewer record or main branch. The later reservation for CL-211 at 529867eb is outside the pin.

| Layer | What was actually checked | Limit |
|---|---|---|
| Catalogue | 116 catalogue deltas replayed from the frozen baseline. All 70 base tables match the available projection in schema entries, ordered row counts and row hashes. All 2,411 event payloads match the JSON originals. SQLite integrity succeeded and the projection lists zero conflicts. | The full review rebuild was killed during local runs. Review decisions were read from the matching projection. They were not independently regenerated. |
| Source inventory | All 3,427 native and 719 comparison file hashes matched. 18 original profiles and 17 supplements give 274 links to 222 distinct anchor names. All 148 original links are present. All 222 names also occur in the declaration index. | A whole-project hash check says nothing by itself about the meaning of the proofs. |
| Manuscript | 56 groups, 436 native declarations in 127 target modules and 51 comparison declarations in 21 modules. Named source intervals were checked for declaration names and prohibited proof placeholders. There are 533 hash-checked files in the selected integration receipts. | A declaration may be a definition or an auxiliary result. The index includes supporting statements beyond the short links in print. |
| Native archive | All 436 native names were located in versioned host exports. Both exported hashes also match the catalogue row for 422 names. The other 14 have host location metadata and export rows without a second catalogue hash pair. | No fresh full environment export was made. |
| Native local run | Lean 4.35.0, build eb6cafb7. 375 names in 116 modules passed both type and axiom probes. Of these, 348 names in 113 modules also have successful local kernel replays. Only propext and Quot.sound appeared. Six declarations use no axioms. | 27 names in three modules have local probes without completed replays. 61 names in 11 modules have source and archived evidence only. The local run is incomplete. |
| Native imports | The line-oriented import walk reaches 1,677 native modules. Its only explicit external import is Init. | Static traversal in the source convention, separate from a kernel check. |
| Comparison | Each of the 51 declarations was checked against current source, the host source hash list and the recorded axiom log. Mathlib pin 56a005855ea17e0b0958f73ec801ae140b0a1679. All 51 recorded lists also contain Classical.choice. | No fresh Mathlib build. The comparison hypotheses and carriers remain in force. |
| Analysis | Theorem 8, Corollary 11 and Theorem 12 give the ordinary real analysis of the observation window and constrained endpoint cost. 27,351 exact finite tests and 1,825 numerical checks passed, including a 120-point circle grid. | These are paper proofs. The finite cost and emission laws have Lean anchors. The new limits and optimization do not inherit formal verification. |
| Document | The 21 pages were rendered for inspection. 241 external links were resolved against the target inventories and edition list, and 17 internal links against their PDF destinations. A second typesetting produced identical text, link destinations and page rasters. | PDF serializations can differ. The TeX source and the review PDF have their own digests. |

### What to inspect first

[REVIEW.md](REVIEW.md) separates the mathematical questions for Claude from the technical replay tasks for Dot. Use [checks/modules_local.tsv](checks/modules_local.tsv) to isolate the 14 incomplete targets. [CNNA_Paper_D2_EN_Pruefnachweis.zip](CNNA_Paper_D2_EN_Pruefnachweis.zip) includes the scripts and logs below.

Local kernel checks of C109Clock, CL104Outlet and CL104TwoTick were killed despite successful probes. Four compilation stops account for the 11 targets without a local object. These were DiagonalReadout, GenesisHaarNonRelaxation, GenesisDRPReservoirPhase and FixedRadiativeRecord. The affected claims include the full shell, the snapshot example, the Ritz filter and the donor exchange. The recorded signal was SIGKILL during memory pressure. A signal supplies no mathematical counterexample.

The first targeted Lake runs did not finish the entire target set. Later runs used single-threaded Lean on individual remaining modules with elaboration asynchrony disabled and warnings as errors. Local build artifacts were reused after source or byte matching. The cache list records the 646 explicitly logged selections. Identical artifacts could also share storage. One early replay invocation could not find Lean on PATH. The corrected runs supersede those launch failures. The separate R249C path replay used a byte-identical regular object file because the replay tool did not discover the symlink. No such attempt is counted as a pass until a zero exit and the module-specific replay message agree.

## Independent reproduction

Download and extract the review archive into its own directory. Keep a second, complete Git checkout of CNNA-Research with the historical Git objects and the canonical toolchain. Use a disposable checkout, with no pending work. Run the following in the extracted directory, replacing the checkout location. Python 3.11 or newer is sufficient for the source checks. The PDF check also needs PyMuPDF.

~~~bash
set -eu
sha256sum --check SHA256SUMS
repo=/absolute/path/to/CNNA-Research
out="$(mktemp -d)"
git -C "$repo" checkout --detach d78726ea42cc091791aaee126b2063b10414bc37
(cd "$repo" && python3 knowledge/review.py rebuild)
python3 catalogue_check.py "$repo" "$out"
python3 source_check.py "$repo" "$out"
python3 exports.py "$repo" "$out"
python3 import_check.py "$repo" "$out"
for name in catalogue.tsv claims.tsv profiles.tsv profile_sources.tsv changes.tsv comparison.tsv imports.tsv modules.txt native_archive.tsv partial.tsv probe.lean.txt receipt_files.tsv statements.tsv summary.json
do
    cmp "checks/$name" "$out/$name"
done
python3 counterchecks.py > "$out/counterchecks.json"
python3 document_check.py "$out"
python3 replay_native.py "$repo" "$out" --gaps
python3 replay_native.py "$repo" "$out"
~~~

The replay script is a strict reproduction path for a separate, adequately provisioned host. It checks the source pin and target objects, runs targeted Lake builds, insists on a named kernel replay for every requested target, and rejects missing names or disallowed axioms. The original host used staged runs and retries. The script's full pass has not been claimed. The optional --reuse flag skips the build, so a result with it must explicitly say so. No tool here writes a catalogue event, creates a review verdict or integrates a candidate.

The TeX can be compiled with XeLaTeX twice or with Tectonic and Latin Modern fonts. In this build Tectonic used local fonts and metrics. The legacy lineno package emitted a source encoding warning. The resulting document has no replacement character, missing glyph, unresolved reference or overfull box. The paper does not require the project checkout for typesetting.

## Files in the archive

- **Source bindings.** claims.txt selects the declarations. checks/claims.tsv maps the keys to exact source intervals. checks/statements.tsv gives abbreviated headers. checks/links.tsv maps the PDF destinations. checks/status.tsv joins the source status to local coverage.
- **Catalogue.** checks/summary.json, catalogue.tsv, profiles.tsv, profile_sources.tsv, changes.tsv, partial.tsv and receipt_files.tsv separate legacy records, closed changes, candidate-only text and hashes. The fine-grained statuses are authoritative at the pin.
- **Native evidence.** checks/native_archive.tsv, imports.tsv, modules.txt, local_native.tsv, modules_local.tsv, attempts.tsv, cache.tsv, dependency.sha256, live_summary.json and lean_version.txt track the evidence levels. checks/axioms.log and kernel.log record the accepted probe and replays. TB.lean.txt is the executed probe. probe.lean.txt covers the full intended set for a rerun.
- **Comparison and checks.** checks/comparison.tsv points to recorded host evidence. checks/counterchecks.json includes the numerical rows from page 12. checks/document.json records targets, layout bounds and hashes. SHA256SUMS covers the extracted files.
