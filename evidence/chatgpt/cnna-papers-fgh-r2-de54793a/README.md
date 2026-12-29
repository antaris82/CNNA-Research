# CNNA · Papers F, G and H · second review

Three English manuscripts revised on 29 December 2026 after six independent reports. Jan Seeck is the editor. This is a review branch. It contains no production change and grants no publication or catalogue approval.

| Paper | Full reading copy | Typesetting source | Links | Review |
|---|---|---|---:|---|
| F | [What does a register count?](CNNA_Paper_F_EN.md) | [TeX](CNNA_Paper_F_EN.tex) | 180 | [#102](https://github.com/antaris82/CNNA-Research/issues/102) |
| G | [Which structures fit together?](CNNA_Paper_G_EN.md) | [TeX](CNNA_Paper_G_EN.tex) | 110 | [#103](https://github.com/antaris82/CNNA-Research/issues/103) |
| H | [When does a view keep time?](CNNA_Paper_H_EN.md) | [TeX](CNNA_Paper_H_EN.tex) | 229 | [#104](https://github.com/antaris82/CNNA-Research/issues/104) |

Read the [response to reviewers](REVIEW_R2.md) for all changes, [host evidence](HOST.md) for the limits of the build results and [probe list](audit/probes.md) for the eleven additions. Use the TeX files for typesetting. The Markdown copies carry the same 519 Lean links and put the cutoff diagram of G into a table. Any PDFs in the adjacent [first-round directory](../cnna-paper-fgh-d78726ea) belong to R1.

## Questions that connect the three papers

1. F transfers a signed two-channel preparation from E to a count law. Which measurements lose the sign? H compares vector reads before squaring and specifies the retained information needed for a continuation.
2. G asks whether restricting a representation preserves a state or a time law. A multiplicity in a Haar trace counts contrast modes. In F a registration counts crossings of a threshold. Check both identifications against D1 and E.
3. For the same six-arm geometry F compares two phases whereas H follows a particular bank under increasing depth. Check the word, preparation, time scale and the order of limits before comparing the resulting shares.

## Evidence and reproduction

The [Lean revision](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37) and [R1 manuscript commit](https://github.com/antaris82/CNNA-Research/tree/de54793a87398c585cfce49455d663c1b1bd7002/evidence/chatgpt/cnna-paper-fgh-d78726ea) remain fixed. The [R2 inventory](audit/anchors.tsv) has 519 entries, 518 distinct qualified names and 178 distinct source files. One source belongs to two papers. The 508 earlier links remain. The eleven new links refer to seven of the same files. The [source checks](audit/source-check.json) cover source bytes, names, locations, both manuscript formats, the host input lists and the alternate Born imports. They establish neither kernel acceptance of every declaration nor a physical interpretation.

The [controls](audit/controls.mjs) were executed in V8. The [results](audit/controls.json) include exact integer tests on 2,601 coordinate pairs and 784 multiplicity sums, and numerical checks of the fourth power, 999 donor cases, 6,561 squared-distance tests and two depth scales. Floating-point samples check examples only. Expect small platform differences in the last decimal places.

Use a full checkout of the review commit with its parent. From this directory, check the source inventory and rerun the independent calculations with Python 3 and a current Node runtime.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B audit/verify.py
node audit/controls.mjs
```

With Lean 4.35.0, reproduce the alternative H22–H24 route separately. The historical failure and the diagnostic result must stay distinct. The R1 replay recipe remains historical evidence.

```sh
python3 -B audit/replay_born.py
```

For the print check, use a Unicode TeX engine with Latin Modern, for example Tectonic, then PyMuPDF. Check missing glyphs, broken references, link destinations, line breaks and overfull boxes in all three outputs. Return the PDF hashes with the logs.

```sh
for paper in F G H
do
    tectonic --keep-logs "CNNA_Paper_${paper}_EN.tex" || exit 1
done
python3 -B audit/verify.py --pdf
sha256sum CNNA_Paper_?_EN.pdf
```

The R2 authoring environment could read and compare the Git sources and run the JavaScript controls. Its shell was unavailable. The Python scripts, a new local Lean run and R2 typesetting therefore await a separate host check. Send each evaluation to its paper issue and the technical return to [#76](https://github.com/antaris82/CNNA-Research/issues/76). Identify prior contributions and distinguish source review, executed checks, findings and remaining assumptions.
