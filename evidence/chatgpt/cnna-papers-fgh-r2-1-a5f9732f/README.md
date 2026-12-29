# CNNA · Papers F, G and H · R2.1

English manuscripts, 29 December 2026. Edited by Jan Seeck. This edition follows the [R2 review](REVIEW_R2_1.md) and keeps the original Lean snapshot. All three papers can be read independently.

| Paper | Question | PDF | Source | Reading copy |
|---|---|---|---|---|
| F | What does a register count? | [11 pages](CNNA_Paper_F_EN.pdf) | [TeX](CNNA_Paper_F_EN.tex) | [Markdown](CNNA_Paper_F_EN.md) |
| G | Which structures fit together? | [10 pages](CNNA_Paper_G_EN.pdf) | [TeX](CNNA_Paper_G_EN.tex) | [Markdown](CNNA_Paper_G_EN.md) |
| H | When does a view keep time? | [12 pages](CNNA_Paper_H_EN.pdf) | [TeX](CNNA_Paper_H_EN.tex) | [Markdown](CNNA_Paper_H_EN.md) |

F separates a record from its history and fixes the order of reflection composition. G asks which algebra, state and dynamics can be combined. H tests which observations retain predictive information and when a limit remains strong. See [the changes by paper](REVIEW_R2_1.md) for the links to A, D1 and E.

## Evidence

* [Host results and limits](HOST.md) separate the 49 requested modules, the extra R2 probes, the Mathlib dependency and the default builds.
* [Source index](audit/anchors.tsv) and [coverage by declaration](audit/coverage.tsv) cover the 520 printed Lean references, including one new direct source citation. The letters N, D, C and M distinguish native, study, historical candidate and Mathlib comparison sources.
* [Checks of the delivered files](audit/results.json) include page, link and label counts. The [mathematical controls](audit/controls.json) and [revision tests](audit/check_revision.json) are finite tests. The argument for each general assertion is given in the text or the linked Lean source.
* [SHA-256 manifest](SHA256SUMS) covers the individual files other than the manifest itself. The accompanying ZIP contains these same files and the manifest. The pinned project sources and the referee archives remain in their Git histories.

## Production record

The three [XeLaTeX PDFs from Claude’s R2 run](https://github.com/antaris82/CNNA-Research/tree/6a390168c6f5c64e20007eb76079b62e3b3e939b/evidence/claude/cnna-papers-fgh-r2-a5f9732f) were verified against their recorded digests. The R2.1 PDFs were produced by revising the PDF page content, using the embedded fonts and updating the reference annotations. The corresponding TeX and Markdown texts were updated in the same revision. Pagination can differ in a new TeX run. This edition was checked with JavaScript in V8, including source digests, declarations, mathematical controls, PDF page contents, text under the link rectangles and exact destinations. No fresh XeLaTeX, Python or Lean execution by the editor's assistant is claimed. The Lean results in this package come from the cited referee and host logs.

## Reproduction

In a full Git checkout of this branch, change to this directory. The source verifier uses the repository, its R1 evidence directory and Git history. PDF checks require PyMuPDF. The numerical tests use Node.js.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B audit/verify.py --pdf
node audit/controls.mjs
node audit/check_revision.mjs
```

The optional diagnostic `python3 -B audit/replay_born.py` requires the pinned Lean 4.35.0 toolchain. It compiles the three H targets with the documented aliases. The original flat chain and its error are recorded in [the host report](HOST.md).

To typeset independently, use a disposable checkout with XeLaTeX, the Latin Modern fonts and the packages listed in the preambles. Run from this directory. The final command permits a new PDF digest and pagination and checks the links.

```sh
for paper in F G H
do
    for run in 1 2 3
    do
        xelatex -interaction=nonstopmode -halt-on-error "CNNA_Paper_${paper}_EN.tex" || exit 1
    done
done
python3 -B audit/verify.py --pdf --rebuilt
```

The earlier referee decisions refer to [R2](https://github.com/antaris82/CNNA-Research/tree/a5f9732f06d71de07c5cc2b79b9cd3726c12cb77/evidence/chatgpt/cnna-papers-fgh-r2-de54793a). This directory records the amended edition only. No Lean source, candidate status or integration decision changes here.
