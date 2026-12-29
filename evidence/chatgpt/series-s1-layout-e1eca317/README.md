# Fourteen revised manuscripts for review

The [series on GitHub](https://github.com/antaris82/CNNA-Research/tree/a28177d8560edc34a18a267b7961229a89a0ae62/papers) contains the pairs specified in [MANIFEST.tsv](MANIFEST.tsv). Paths in this table are relative to the papers directory. Each patch here compares one previous active source at e1eca317f898ab5033bf2fcdd2d6a68be7fa504c with its replacement. The previous votes remain attached to the previous files. Review of these versions is pending. Y.1 is a separate proposal.

## What to check

- Body paragraphs have 6 pt of space with 1 pt of stretch and 0.5 pt of shrink. Lists and short source lines have local spacing. The contents include sections and subsections. A title or a page number opens its section. The footer returns to the contents.
- A.2 retains the opening before the contents. Page 3 asks what persists on a second look. Page 41 offers a way into Y.1. The reference into D.2 uses a section identifier. D.1 clarifies the source of the forum question. Inspect the small punctuation, source and bibliography corrections in B.1, C.1 and E.2, including the corrected DOI in C.1.
- Z.1 presents the scope of the direct citation count. Its denominator is a pinned inventory. Y.1 explains how the catalogue can miss a directly cited module.

## Checks performed

The page count went from 303 to 337. All 625 contents entries and 337 footer destinations were checked. The 2,839 direct Lean links have the same order and targets in the fourteen TeX sources. The PDF destination sets agree with the previous PDFs. A text comparison of 9,203 delimited mathematical spans also agreed. The count excludes navigation lines and cannot establish equivalence of the prose. The patches record the full source changes.

Use pdfLaTeX for E.1, E.2 and Z.1 and XeLaTeX for the other eleven. Run until the auxiliary files and contents stabilize, allowing at least three passes. The project verifier selected 14 active pairs in 83 register rows. It checked the paper register and existing evidence. No fresh Lean build, scientific approval or release is implied.
