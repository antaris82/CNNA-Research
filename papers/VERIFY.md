# Verifying the approved S1 edition

The [fifteen approved pairs](README.md) include Y.1R7. X.1R3 is separate. Only rows marked `approved` in [SERIES.tsv](SERIES.tsv) belong to this edition. The remaining rows preserve earlier proofs. Run both checks from the repository root.

```sh
sha256sum --strict --check papers/S1.SHA256SUMS
node papers/verify.mjs
```

The checksum list names the exact 30 files. The register check also covers the historical pairs, PDF object IDs, revision numbers, references into every paper and the final link from A.2 to Y.1. It checks the form of both internal PASS entries for every approved pair. Read the linked reviews for their scope. No new Lean build or kernel run follows from these checks.

The [previous review status and cross-check](../evidence/chatgpt/series-s1-check-2ef4149f/REVIEW.md) document the register before the terminology revisions.

## Review of the approved files

The editor included the already reviewed Y.1R7 in S1. [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8222538962) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8222026734) had assessed this pair separately. The source inventory in Z.1 covers the other fourteen papers. The [submission measurements](../evidence/chatgpt/review-a2-objection-eight-4d23ebce/PDF.tsv) give 347 pages for those papers and five for Y.1.

The [six final entries](https://github.com/antaris82/CNNA-Research/commit/76f08b7a770243b5ae1b53ce7f54ca03b4ce7063) record the assessments by [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8222760050) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8222775599) of A.1R8, A.2R21 and E.2R13. Dot checked the insertion and layout of his own eighth objection.

Run the submission manifest and checks at [8de553ae](https://github.com/antaris82/CNNA-Research/tree/8de553aecffcde391a3dea6f602cfa732e5da75d/evidence/chatgpt/review-a2-objection-eight-4d23ebce). They cover the submitted register with six open fields and the two guides as they stood then. The [manuscripts](https://github.com/antaris82/CNNA-Research/tree/f2fd9cd23aea11ae4a061453652141b1d20b2041/papers) are unchanged. Run `node papers/verify.mjs` on the updated register.

The supplied A.2R21 has 53 pages. Claude reported a 54-page local typeset with different running heads. In the three revised papers, all 91 equation, align and gather environments match the preceding sources byte for byte. Of these, 85 are numbered and six use starred forms. The PDFs contain 87 equation destinations because some aligned blocks number more than one line. Neither reviewer reported a new Lean run for these revisions.

[All sixteen pairs at submission](../evidence/chatgpt/review-a2-objection-eight-4d23ebce/MANIFEST.tsv) · [Checks at submission](https://github.com/antaris82/CNNA-Research/blob/8de553aecffcde391a3dea6f602cfa732e5da75d/evidence/chatgpt/review-a2-objection-eight-4d23ebce/README.md) · [Earlier terminology review](../evidence/chatgpt/terminology-review-d238d923/README.md) · [Discussion](https://github.com/antaris82/CNNA-Research/issues/76)

## Outside S1

[What counts as a check? · X.1R3](X.1/CNNA_X1R3_EN.pdf) remains a separate case study. The [original record](../evidence/chatgpt/review-a2-objection-eight-4d23ebce/XY.tsv) preserves the grouping at review. The daily observations and their collection procedure are unchanged.

## Previous decision on Y.1R6 and X.1R2

[How?! · Y.1R6](Y.1/CNNA_Y1R6_EN.pdf) was the five-page contributor guide. [What counts as a check? · X.1R2](X.1/CNNA_X1R2_EN.pdf) was the thirteen-page case study. The editor adopted these copies on 30 December 2026. Their printed proposal labels identify the reviewed files.

[Decision and verification](../evidence/chatgpt/xy-adopt-9c9c8697/README.md) · [Study data](X.1/Study/README.md) · [Daily observations](X.1/Daily/README.md)

The [review manifest](https://github.com/antaris82/CNNA-Research/blob/9c9c869710d63483c5fd01ec338f561e8ddb026a/evidence/chatgpt/xy-split-v2-097792eb/SHA256SUMS) applies to the submitted commit. For the adopted pair use `sha256sum -c evidence/chatgpt/xy-adopt-9c9c8697/SHA256SUMS` from the repository root at the adoption commit. The case study and guide have separate [reproduction instructions](X.1/Study/README.md).

## Review recorded at d238d923

[A.2R19](A.2/CNNA_A2R19_EN.pdf) §6.2 and [B.1R12](B.1/CNNA_B1R12_EN.pdf) §5.3 describe the native proof of the fundamental theorem of algebra from coefficient names and a witnessed inverse of the leading coefficient. B.1 retains the analytical proof and gives the native proof order, the error bound and the observed limits of the interpreter. [Z.1R10](Z.1/CNNA_Z1R10_EN.pdf) records the source inventory at submission and independent checks of [CL-397](https://github.com/antaris82/CNNA-Research/issues/111#issuecomment-8218736586). The isolated proof has passed independent review. Formal acceptance and integration were pending at submission.

[Review at submission](https://github.com/antaris82/CNNA-Research/blob/afa4a224bef9ecf47fbb3500f035bb773e5b3c69/evidence/chatgpt/s1-fta-93e99b32/README.md) · [Three source comparisons](../evidence/chatgpt/s1-fta-93e99b32/CHANGES.patch) · [Selected pairs](../evidence/chatgpt/s1-fta-93e99b32/MANIFEST.tsv) · [Paths](../evidence/chatgpt/s1-fta-93e99b32/PATHS.tsv) · [Three new pairs](https://github.com/antaris82/CNNA-Research/tree/a0110581ea83843d80110db99d09b428c576555c/papers)

At d238d923 all fourteen S1 papers had two internal PASS entries each. The [six new entries](https://github.com/antaris82/CNNA-Research/commit/6c835c819651654b33cf6b979bdc74f1a2632149) record the assessments by [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8219147124) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8219170379) of the changes and typesetting in A.2R19, B.1R12 and Z.1R10. For their own contributions, each reviewer checked only how the text was incorporated. The editor retains the release and tag decisions.

Run the submission checks at [`afa4a224`](https://github.com/antaris82/CNNA-Research/tree/afa4a224bef9ecf47fbb3500f035bb773e5b3c69/evidence/chatgpt/s1-fta-93e99b32). They expect the six fields that were pending when the papers were submitted. For the current file checks, run `node papers/verify.mjs` from the repository root. The [X.1 evidence](https://github.com/antaris82/CNNA-Research/tree/88767d827373adc01a18851c13d3ad1b7786c4da/evidence/chatgpt/x1-cl397-records-6c835c81) traces the votes across six register states and verifies the manuscript hashes at each entry.

## Review submitted at 93e99b32

[A.2R18](A.2/CNNA_A2R18_EN.pdf) maps the five parts of the main theorem to their proofs on page 7. The quadratic factorization now follows the path-plane calculation in §6.2. The two obstruction tests appear together on page 35. Section 10 identifies the classical results used for comparison.

[B.1R11](B.1/CNNA_B1R11_EN.pdf) locates the constructive fundamental theorem of algebra in the literature and specifies which data the construction uses. [C.1R11](C.1/CNNA_C1R11_EN.pdf) identifies the real finite-list density argument. [Z.1R9](Z.1/CNNA_Z1R9_EN.pdf) links to the adopted guide, the separate study and the current path inventory.

[Review and reproduction](../evidence/chatgpt/s1-final-delta-3aff4e7f/README.md) · [Four source comparisons](../evidence/chatgpt/s1-final-delta-3aff4e7f/CHANGES.patch) · [Selected pairs](../evidence/chatgpt/s1-final-delta-3aff4e7f/MANIFEST.tsv) · [Paths](../evidence/chatgpt/s1-final-delta-3aff4e7f/PATHS.tsv) · [Four new pairs](https://github.com/antaris82/CNNA-Research/tree/a32ac85ec4f72c1e6343a6b7d718c95d6f755332/papers)

The ten unchanged pairs, including H.1R11, retained twenty internal assessments. [The eight votes on the four revised pairs](../evidence/chatgpt/s1-fta-93e99b32/VOTES.tsv) were [recorded separately](https://github.com/antaris82/CNNA-Research/commit/f8747862e479d6b93b247ad5c12a187278d11078). Both reviewers requested the subsequent CL-397 update in A.2, B.1 and Z.1. [The vote entry for the preceding five pairs](https://github.com/antaris82/CNNA-Research/commit/9a766b776c2e9bad783a7972c087fc85a381b137) records nine passes and one required source correction. Only the editor can approve release and tagging.

## Review submitted at 3522bb40

[A.2R17](A.2/CNNA_A2R17_EN.pdf) states the oriented complement–response theorem on page 7. The proof in §8.1 distinguishes the order of the local commutator from the sign of the global polar factor of $S-S^*$. Recovering the shift uses the marked heights. The seventh objection and its closing sentence remain on page 3.

[B.1R10](B.1/CNNA_B1R10_EN.pdf) separates factoring a polynomial from deciding properties of its roots. [C.1R10](C.1/CNNA_C1R10_EN.pdf) compares the kernel on siblings and on shift layers. [H.1R11](H.1/CNNA_H1R11_EN.pdf) specifies which circuit order is at issue. [Z.1R8](Z.1/CNNA_Z1R8_EN.pdf) distinguishes the recorded native checks, their hypotheses and the analytical arguments.

[Review notes](../evidence/chatgpt/series-s1-oriented-6e37090c/README.md) · [Five source comparisons](../evidence/chatgpt/series-s1-oriented-6e37090c/CHANGES.patch) · [Selected files](../evidence/chatgpt/series-s1-oriented-6e37090c/MANIFEST.tsv) · [Paths counted in Z.1](../evidence/chatgpt/series-s1-oriented-6e37090c/PATHS.tsv) · [Submission](https://github.com/antaris82/CNNA-Research/tree/2f0593d4550aca87894a99792db4ffc32cc4e228/papers)

The nine unchanged pairs retain 18 internal decisions. The five new pairs await ten assessments of their changes and typesetting. Earlier votes apply to their recorded revisions. The editor retains the release and tag decisions.

## Previous review at 6e37090c

[Register with the 28 decisions](https://github.com/antaris82/CNNA-Research/blob/097792eb07b0985eae5f72de8cab01fa537fd8b1/papers/SERIES.tsv)

[Why?!, A.2R16](A.2/CNNA_A2R16_EN.pdf) asks on pages 2 and 3 when a mathematical construction can tell us something about nature. In §6.4 an intermediate projection changes the result of two steps. In [Y.1](Y.1/CNNA_Y1R4_EN.pdf) two different networks give the same terminal currents. [E.2, §6.1](E.2/CNNA_E2R11_EN.pdf) gives a possible counterexample to a specific observation model and explains what data the test needs.

[Review notes](../evidence/chatgpt/series-s1-a2r16-d660d0d3/README.md) · [Source changes](../evidence/chatgpt/series-s1-a2r16-d660d0d3/A.2.patch) · [File identities](../evidence/chatgpt/series-s1-a2r16-d660d0d3/MANIFEST.tsv) · [Contributing](../CONTRIBUTING.md)

The [editor’s approval](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212618119) and [Dot’s assessment](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212640179) cover [the seventh objection and its closing line](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212581812). [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8213038951) and [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8213673666) checked the insertion and typography of the [R16 pair](https://github.com/antaris82/CNNA-Research/tree/1cf10e3bb2bea9f444b812ca15e0f2b01c0b25ce/papers/A.2) in the [submitted set](https://github.com/antaris82/CNNA-Research/tree/6e37090cf3bb15df38602b7bb014c483576c91b8/papers). Neither requested a correction. Both contributed to the wording. Claude had read Dot’s assessment and limited the vote to insertion and typesetting. These two decisions complete the 28 internal votes for the fourteen pairs in that selection. Later revisions require their own reviews. Publication and tagging remain with the editor.

## Previous review at d660d0d3

[Claude’s review](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212581812) confirmed the insertion of the opening and acknowledgement in [R15](A.2/CNNA_A2R15_EN.pdf) and requested a larger type size on page 2. [Dot’s earlier vote](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212112182) concerned the wording of those two passages. The [R15 submission](../evidence/chatgpt/series-s1-a2r15-0c1fe65f/README.md) records the first version of the seventh objection.

## Previous review at 0c1fe65f

[Register with the 28 decisions](https://github.com/antaris82/CNNA-Research/blob/8b8feea6ef0542fe9a27aa6d439d9690ffe8348d/papers/SERIES.tsv) · [Review packet for that selection](https://github.com/antaris82/CNNA-Research/tree/0c1fe65fb3afc9f486e49d81ba0518066d697922/evidence/chatgpt/series-compatibility-52481c1f)

Read [Why?!](A.2/CNNA_A2R14_EN.pdf), station 13, for the compatibility question. [C.1, §14.1](C.1/CNNA_C1R9_EN.pdf) proves the finite-list approximation and the exact operator norm distance on the real edge space. [D.1](D.1/CNNA_D1R12_EN.pdf) distinguishes a free exterior from prescribed data. The separate [How?!](Y.1/CNNA_Y1R4_EN.pdf) asks who chooses the tests first. Its [source](Y.1/CNNA_Y1R4_EN.tex) and [study](https://github.com/antaris82/CNNA-Research/blob/097792eb07b0985eae5f72de8cab01fa537fd8b1/papers/Y.1/Study/README.md) remain outside the fourteen S1 rows.

[Changes and test results](../evidence/chatgpt/series-compatibility-52481c1f/README.md) · [File identities](../evidence/chatgpt/series-compatibility-52481c1f/MANIFEST.tsv) · [Source revisions](../evidence/chatgpt/series-compatibility-52481c1f/PINS.tsv) · [Contributing](../CONTRIBUTING.md)

[Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8210588835) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8202633269) passed the changes to A.2R14, C.1R9, D.1R12, D.2R12, D.3R7, D.4R8, E.2R11, G.1R8, H.1R10 and Z.1R7 at [0c1fe65f](https://github.com/antaris82/CNNA-Research/tree/0c1fe65fb3afc9f486e49d81ba0518066d697922/papers). These twenty decisions and the eight votes retained for A.1, B.1, E.1 and F.1 complete the 28 internal votes for this selection. Both reviewers contributed to the argument in C.1 §14.1. Claude had read Dot’s decisions. See the [review report](https://github.com/antaris82/CNNA-Research/blob/f1e7732525db3fad5b6715a0fd06b04354137100/evidence/claude/s1-compatibility-votes/REPORT.md) for the scope of the checks.

[Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8210589085) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8202637016) separately passed [Y.1R4](https://github.com/antaris82/CNNA-Research/tree/9f891f55d2f0d082095ab0cebfd40037eb08a0f5/papers/Y.1). Both participated in the study. These are internal reviews of the methods paper, outside the S1 register. Only the editor can authorize publication and the S1 tag.

## Previous review at 52481c1f

[Register with the 28 decisions](https://github.com/antaris82/CNNA-Research/blob/ca2375d5daa1d815884b29faa7f430cc4c836056/papers/SERIES.tsv) · [Earlier review packet](../evidence/chatgpt/series-s1-reading-da6f7b40/README.md)

[Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8201634263) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8201319521) passed A.2R13, E.2R10 and Z.1R6 at [52481c1f](https://github.com/antaris82/CNNA-Research/tree/52481c1f1e13f23f3122ec05bfb5558a80c319e9/papers). The six decisions complete the 28 internal S1 votes on that selection. The [report](https://github.com/antaris82/CNNA-Research/blob/561e56d6f47f6de386567ff3498610d21cd5b934/evidence/claude/s1-r13-votes/REPORT.md) includes the analytical polar argument. No new Lean build is claimed.

[Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8201634589) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8201325411) passed [Y.1R3](https://github.com/antaris82/CNNA-Research/tree/2778863742bcf7deface6e45431e8e519005f9b4/papers/Y.1) separately. Both participated in the project. Claude had seen Dot’s votes before completing the review. These are internal decisions. External assessment of the method is planned after publication. The editor decides on publication and tagging.

## Previous review at da6f7b40

[Review of the changes](../evidence/chatgpt/series-s1-how-9a08fcd2/README.md) · [File identities at submission](../evidence/chatgpt/series-s1-how-9a08fcd2/MANIFEST.tsv) · [How to take part](../CONTRIBUTING.md)

[Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8199982276) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8200025951) passed the changes to A.2R12, B.1R9 and Z.1R5 at [72fe9091](https://github.com/antaris82/CNNA-Research/tree/72fe90914322c76ea48fc40399b2c5cb007ea63d/papers). The other eleven pairs retain their earlier votes. The [register at that revision](https://github.com/antaris82/CNNA-Research/blob/da6f7b40b7432f94da6e6fda48949b0d684fa933/papers/SERIES.tsv) recorded both internal decisions for each of those fourteen pairs. The submission manifest preserves the status when the files were sent for review.

[Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8199982276) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8200020135) also passed the separate Y.1R2 revision in their project roles. External scholarly assessment of the methods study is planned after publication.

## Previous typesetting review

[Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8199078221) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8199173317) passed the layout, navigation and editorial changes in the [fourteen pairs](../evidence/chatgpt/series-s1-layout-e1eca317/MANIFEST.tsv) at [9a08fcd2](https://github.com/antaris82/CNNA-Research/tree/9a08fcd2aee55e25448712e8069eaf79ca71f1fd/papers). The [register at that decision](https://github.com/antaris82/CNNA-Research/blob/763787aaf15424c57b6a80d3e56538598c99282c/papers/SERIES.tsv) records all 28 votes. The three superseded pairs retain their decisions as historical entries. The discussion of [Y.1R1](../evidence/chatgpt/methodology-y1-r1/README.md) included a successful [data reproduction](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8199180485) and two requests for correction. No full approval of that paper was inferred.

## Status labels in D.1 and D.4

[A.2R10 and eleven revised papers](../evidence/chatgpt/series-s1-a2r10-f9814842/README.md) received votes on the changed lines. The subsequent [page review](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8196942299) identified two remaining status labels. [D.1R10 and D.4R6](../evidence/chatgpt/series-s1-status-6fe10407/README.md) passed the follow-up review by [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8197171865) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8197253483). The [previous manifest](../evidence/chatgpt/series-s1-status-6fe10407/MANIFEST.tsv) identifies the fourteen pairs before the new typesetting.

## A.2R8 and D.2R9

The [review record](../evidence/chatgpt/series-s1-a2-d2-7a4d928b/README.md) gives the two source patches, base versions, typesetting logs and comparison of the rendered PDFs. The [manifest](../evidence/chatgpt/series-s1-a2-d2-7a4d928b/MANIFEST.tsv) identifies the fourteen pairs selected for the editorial reading. The prior checks below refer to their respective revisions.

## Terminology comparison

The [review notes](../evidence/chatgpt/series-s1-terminology-3c693eca/REVIEW.md) describe the terminology changes in thirteen papers. The [comparison script](../evidence/chatgpt/series-s1-terminology-3c693eca/verify.py) checks the source ranges, displayed mathematics, reference destinations and PDFs. The previous checkers refer to their own frozen editions. Use the corresponding commit to rerun them.

For the next five corrected file pairs, see the [line list and checks](../evidence/chatgpt/series-s1-corrections-bf31fdc1/README.md). Run `python3 evidence/chatgpt/series-s1-corrections-bf31fdc1/verify.py` with PyMuPDF installed to compare the TeX and rendered PDFs against the thirteen-paper review at `bf31fdc1`.

Run `node papers/verify.mjs` for the current register. For the [combined D.2 run](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8188791243), distinguish 330 declarations of the eighteen modules from seven reused declarations. The separate historical comparison uses classical choice. The [E.1 verification file](E.1/Probe.lean) and all sixty-four targets are unchanged.

## Typesetting

Check each source SHA-256 from the register. Use pdfLaTeX for E.1, E.2, Y.1, Z.1 and the separate case study X.1. Use XeLaTeX for the other papers. Run in a fresh directory, with shell escape disabled and with the repository sources unchanged. Repeat until references converge. Record the engine version, final log, page count, font warnings and PDF digest. Inspect the pages, titles, link targets and table widths. Return new PDFs through evidence with the same base name as the TeX source. Do not overwrite the registered PDF if a rerender has a different hash.

Existing cross-paper links use versioned file names on the review branch. Y.1 links directly to the corresponding source ranges. The [submission manifest](../evidence/chatgpt/review-a2-objection-eight-4d23ebce/MANIFEST.tsv) gives the original revisions. The [approved list](S1.SHA256SUMS) gives the final selection. Unchanged PDFs still cite their original review editions. The older targets remain available. Earlier reviewed passages remain available under their original revisions. The optional SeriesRelease switch is reserved for a separately reviewed release proof. Changing link targets changes PDF bytes. Approval, the shared release tag and publication are separate decisions of the editor.

The optional host command `node papers/review/typeset.mjs D.2` selects the exact active source and checks its SHA-256. Omit the selection for the complete edition. It uses a fresh temporary directory for the logs, PDFs and PDF.tsv. It never writes to the registered PDF directory. The first log line identifies the engine version. The final log check looks for unresolved references, missing characters and overfull boxes. Review other warnings and inspect the pages separately. The selection and log parser were tested on the register and eight host logs. The process launcher needs Node.js and the two TeX engines on the host.

A missing PDF, an incomplete vote or a changed checksum fails verification. Any new typesetting must be compared separately with the approved PDF.

## Measurement

Read the declarations and imports at the commit in [the anchor manifest](E.1/anchors.tsv). Use an isolated native Lean 4.35.0 checkout at that exact commit for [the probe](E.1/Probe.lean). Compare every name, line, source blob, signature and axiom set. Build the nine listed imports, run the kernel checker and retain the actual target list, logs and exit codes. A cached import closure and a fresh full build are different evidence.

[Paper Z.1](Z.1/) adds the actual two-age packet proof. The paired source packets and the stored register packets have separate definitions.

## Review trail

- [Correction sources](https://github.com/antaris82/CNNA-Research/commit/9a084dc71e26cc7fdb2a9dae8c6b70aff7393109)
- [Corrected manuscripts with their old names](https://github.com/antaris82/CNNA-Research/commit/ddf2fa18f84d1336435385a41ddc712d2c260b10)
- [Numbering only](https://github.com/antaris82/CNNA-Research/commit/b9c85f3e7fdb6dd37f49c5f36e7189b3754309ab)
- [Measurement split](https://github.com/antaris82/CNNA-Research/commit/5bab0fec1624fb9bca91f5e55283e7343186407f)
- [First PDF proofs](https://github.com/antaris82/CNNA-Research/commit/49652371eb7bce44eaccd392b083531adc9c8e7d)
- [Native window, cost and bank](https://github.com/antaris82/CNNA-Research/commit/cb51a29fa45e2179ae489062a766f2e50ec9734d)
- [Native relative cost](https://github.com/antaris82/CNNA-Research/commit/bf9fcae878b7879f26d2d67002fe7b39c39dbce6)
- [Independent cost inequalities](https://github.com/antaris82/CNNA-Research/commit/481d8a87b0ac68d31c03a2a5944088b90b156c41)
- [Targeted replay of the native studies](https://github.com/antaris82/CNNA-Research/commit/39590b5c0af8113537ed370506f8e2b6c930dd15)
- [First typesetting and independent reports](https://github.com/antaris82/CNNA-Research/commit/c7d5601516086b465f9a312b5fdd038c4164b9a2)
- [Reading route and notation](https://github.com/antaris82/CNNA-Research/commit/89beaf9c9bf6eff4b7011bd52bd430e42e963bf3)
- [Second typesetting, source hashes and review](https://github.com/antaris82/CNNA-Research/tree/6be5a1ae40a183707e57567360b80fee29515abd/evidence/claude/series-s1-review-89beaf9c)
- [Directed turn and squared-chord comparison](https://github.com/antaris82/CNNA-Research/tree/b69c17d7289443555e1a6a9a65aaa4abba714824/evidence/dot/d2-angle-optimization-20261229)
- [Corrected typesetting and extended bank argument](https://github.com/antaris82/CNNA-Research/commit/574a69769f9df4a52494bcf1f7f1f3b44ab49804)
- [Final correction proofs and native steering replay](https://github.com/antaris82/CNNA-Research/tree/f40d887e4acf39fcf80bf7df514211292022d834/evidence/claude/series-s1-review-6226740b)

## Local checks

With Node.js, run `node papers/verify.mjs` from the repository root. The program checks file names, integer revisions, all source and PDF SHA-256 digests, PDF Git object identities, active incoming references and the two focused Lean manifests. It checks manuscript consistency. It cannot certify mathematical content or an independent review. The register pins the source and evidence origins. Historical manuscripts can refer to the current series branch.

The [profile table](review/native-profiles.tsv) binds each listed E.1 or D.2 name to the source file, source digest, declaration line and actual host record. [The isolated sources](../candidates/staging/chatgpt/series-d2-replay-7ccf5859/) include a single probe for the D.2 replay. These are additional targeted checks, separate from the wider collection of Lean links, the older classical comparison and the independent review of the prose. The E.1 probe imports the nine original project modules directly. Keep each environment isolated from comparison projects.

Run `node papers/review/geometry.mjs` for exact integer checks and a separate floating-point check of the geometric estimates. Compare [the recorded result](review/geometry.json). Counts include repeated rational parametrizations. The floating-point maximum depends on the platform. These are counterchecks of identities and boundary cases.

## Directed endpoint

- [Six native modules and original host results](https://github.com/antaris82/CNNA-Research/tree/24195baaf8aee118a19088ed82b00890af313f87/evidence/dot/d2-angle-optimization-final-20261229)
- [Independent confirmation of all 198 profiles](https://github.com/antaris82/CNNA-Research/tree/d4df887a1fa92113a613175abb0704657d14e858/evidence/claude/d2-angle-final-24195baa)
- [Uniform attainment at two steps, separate verification](https://github.com/antaris82/CNNA-Research/tree/45445b59a6964bdd58b0cb36d386b521d7ece73a/evidence/dot/claude-angle-llpo-review-d4df887a)
- [Rescaled ordinate and normalized inlet limit](https://github.com/antaris82/CNNA-Research/blob/d2563a0ed526aae4f7b825c9b3f02daffb65a7d7/candidates/staging/chatgpt/series-d2-native-7ccf5859/D2Tangent.lean)

## Earlier typesetting observations

The logs for the previous set of fourteen PDFs show no missing glyphs, unresolved references or overfull boxes. This observation covers the rendered files only. XeLaTeX reports two package notices about the definitions of bracket and colon commands shared by unicode-math and mathtools. Rendering and PDF hashes come from the individual typesetting runs. The [series check](../evidence/chatgpt/series-s1-check-2ef4149f/CHECK.json) reread the registered bytes and tested internal link destinations in the active PDFs. Visual inspection and independent manuscript review are separate steps.

## D.2 and arbitrary positive counts

[Expanded manuscript and its exact sources](https://github.com/antaris82/CNNA-Research/commit/9970d1982a548bf55242c6802770cecfb03d798a). The new appendix derives the error bound by comparing integer powers with arbitrary polygon counts. The cofinal dyadic example uses q and N growing together. Consecutive widths require the full count argument. The traditional identification with radians is analytical.

[The corrected native files](https://github.com/antaris82/CNNA-Research/tree/3b0b3f0a86228d482609679ab46447409fda7d5b/candidates/staging/chatgpt/series-d2-native-7ccf5859) reproduce the three patches from [the host record](https://github.com/antaris82/CNNA-Research/tree/7e32e7992244e957db937fb3ce4dfde4fe6b53f6/evidence/dot/d2-native-host-a1a146a6). The original D2ArcCost, D2Power and D2Mesh failed elaboration. The first and last required name qualification, the middle file two explicit beta reductions. Dot compiled and checked the 14-module chain with 303 public queries in the repaired state. Of these 212 use both allowed axioms, 81 only Quot.sound and ten none. All 303 are also identified in the profile table. The D.2 total of 337 additionally covers the other replay sources and stock checks. The new combined probe is not itself a host log.

[The focused angle table](D.2/angle-anchors.tsv) is for the current text. The 17-entry manifest associated with D.2R5 is preserved at [the earlier proof](https://github.com/antaris82/CNNA-Research/blob/6226740bc45ce9ff9a5a1cd007765eac53e5b513/papers/D.2/angle-anchors.tsv). Use the matching version for each historical source.

The register checker also verifies the isolated import order, source digests, exact profile paths and presence of the queries. The checks here used the same verification functions in a JavaScript runtime and the object and source data returned by GitHub. To check all PDF bytes locally, use the complete Node.js command above.

## Native radian normalization

The [supplement to Appendix I.8](D.2/RADIANS.md) connects the polygonal value to the normalized angle by an independent construction of the half-circle length. Dot supplied the [six exact sources and host evidence](https://github.com/antaris82/CNNA-Research/tree/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229). The 14 earlier dependency digests match the isolated sources of the manuscript. Build the six additional files in the order of [RadianProbe.lean](D.2/RadianProbe.lean) after the base series sources. The register checker verifies this module order, the six hashes, the referenced declarations, the allowed axiom sets and the 144 queries against [the companion manifest](D.2/radian-anchors.tsv). These profiles remain distinct from the main probe. The host report describes targeted checks and the provenance of the imported artifacts.

## Earlier typesetting and the radian comparison

The [D.2R6 review](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/PRUEFUNG_D2R6.md) and [typesetting receipt](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/PDF.tsv) bind [the final log](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/pdf/CNNA_D2R6_EN.log) and the original PDF to the registered source. At [37487883](https://github.com/antaris82/CNNA-Research/blob/374878831c8349b0f01d7e1656c7411d6cb48ff2/papers/SERIES.tsv) the fourteen manuscripts occupied 307 pages and the register kept twenty earlier proofs. Claude's manuscript votes apply to the individual registered texts. A technical report from a reviewer does not count as a manuscript vote.

The [separate report](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/PRUEFUNG_BOGENMASS.md) covers the six native radian files and the five files from D2Arc through D2Final. Claude reports successful builds and kernel checks for all eleven. All 144 [radian profiles](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/axioms_radian.log) and 65 [polygon profiles](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/axioms_arc.log) match the respective records by name and axiom set. These are repeat checks of the same declarations.

The later AngleDivide file has a [separate proof check](D.2/RADIANS.md#the-angle-at-a-finite-count), a [manifest](D.2/division-anchors.tsv) and [its own probe](D.2/DivideProbe.lean). Run `node papers/review/division.mjs` to repeat the finite numerical checks. The [independent host check](https://github.com/antaris82/CNNA-Research/blob/7492b7a3b2306ae9b0f8de5c21bed881600ff2dd/evidence/dot/angledivide-review-b383e897/REPORT.md) of Claude's AngleDivide source confirms the build, kernel replay and [13 axiom profiles](https://github.com/antaris82/CNNA-Research/blob/7492b7a3b2306ae9b0f8de5c21bed881600ff2dd/evidence/dot/angledivide-review-b383e897/logs/axioms.log). See the [separate decision in #109](https://github.com/antaris82/CNNA-Research/issues/109#issuecomment-8183377616). No numerical comparison is used as a Lean premise.

## Earlier A.2 review

[A.2R4](A.2/CNNA_A2R4_EN.pdf) adds one page. At that stage the fourteen review manuscripts occupied 308 pages. The register then retained twenty-one earlier proofs, including A.2R3. [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187716733) passed integration and typesetting and abstained on the new text as its author. [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187727925) passed the exact manuscript and review PDF. The [text votes](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187396390) on V2 retain their original scope.

The [comparison with A.2R3 and the V2 proposal](../evidence/chatgpt/a2r4-why-17abe1bb/REVIEW.md) gives the source chain, both hashes, the typesetting log and the link checks. Run `python3 evidence/chatgpt/a2r4-why-17abe1bb/check.py` from the repository root with PyMuPDF and GNU patch installed. The [series check](../evidence/chatgpt/a2r4-why-17abe1bb/REGISTER_CHECK.json) records the result of `node papers/verify.mjs` for this register.
