# A.2R4 · Why?!

29 December 2026 · Editorial review copy · [PDF](../../../papers/A.2/CNNA_A2R4_EN.pdf) · [TeX](../../../papers/A.2/CNNA_A2R4_EN.tex)

## Origin and scope

The starting point is [A.2R3 at 37487883](https://github.com/antaris82/CNNA-Research/blob/374878831c8349b0f01d7e1656c7411d6cb48ff2/papers/A.2/CNNA_A2R3_EN.tex). Its source and PDF remain available under their own names. Claude supplied [the second proposal](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187259401) and the [original patch](https://github.com/antaris82/CNNA-Research/blob/17abe1bbbd9969b3ddc32705e122f94e80d1cae2/evidence/claude/a2-why/A2_WHY_V2.patch). The three statements about early choices in the project rely on the editor's confirmation. The paper gives no names or links to forum discussions.

[Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187338324) and [ChatGPT](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8187396390) voted for incorporating V2 with clarifications. Claude wrote the proposed text and abstained from that vote. The review of its integration and typesetting in this PDF is a separate step. No approval of the edition is implied.

## Where to look

| Page | Check |
|---|---|
| 1 | The opening question asks which data a construction needs. The normalized commutator acts on its image plane. |
| 2 | The fifth obstacle concerns a structure already available to the author. The sixth concerns a rule chosen for the result it supplies. The working rule is a methodological commitment. |
| 2 | The dependency on counting is specific to A.1. The path triples must be admissible. The field operations come from the constructed fraction field. The B.1 row uses the witnessed alternative. |
| 2 | D.2 concerns existence of two equal minimizing steps for each bare endpoint. In E.1, the matched data are the means of the quadratic readouts. Exclusive occupation has frequency one in one list and zero in the other. |
| 19, 30–31 | The local quarter-turn need not commute with its generating projections. Section 8.1 requires commutation with both chosen complement projections at every sector. Section 8.3 uses a witness pair for mixed signs. |
| 36 | The comparison with [Stueckelberg](https://doi.org/10.5169/seals-113093), p. 728, equations (0.5)–(0.9), distinguishes his simplifying assumption of a common operator from the one-plane construction. |
| 39–40 | Station 6 distinguishes the reflection product from the normalized commutator. The conclusion returns to the opening question and then to the full tree. |

## Reproducing the comparison

The V2 patch has SHA-256 `16950bbd06535a46d45b7cec9d7a476e2b34d0075e55ee3146d5ce6cd85f7a34`. It applied to the R3 source with zero fuzz and no offset. The intermediate source has SHA-256 `a32347eae33376e9af9a9031279139ec12d952cccb4671bab8333343af170522`. [The second patch](V2_TO_R4.patch) records every edit from that intermediate text to R4, including the revision on the title page.

Run `python3 evidence/chatgpt/a2r4-why-17abe1bb/check.py` from the repository root with PyMuPDF and GNU patch installed. The [comparison](CHECK.txt) includes recovery of the intermediate text from R4. It checks every internal PDF destination, compares Lean URLs in order in the sources and compares the PDF annotations with multiplicities. Line wrapping can split one source link across several annotations. The source index counts 137 label and claim commands, including one macro template. There are 136 distinct instantiated labels. The 58 numbered equation blocks, four TikZ pictures and both verbatim blocks agree with R3. No Lean file changed or was rebuilt for this revision. These checks cover manuscript identity and link preservation. They do not replay the kernel or fetch every external target.

The command `node papers/review/typeset.mjs A.2` used three XeLaTeX passes with shell escape disabled. The local XeLaTeX format was generated from the installed TeX Live 2025 files using English hyphenation patterns. The [receipt](PDF.tsv) identifies the registered 48-page proof. The [last log](CNNA_A2R4_EN.log) contains two unicode-math notices about mathtools bracket and colon macros. There were no missing characters, unresolved references or bad boxes. All pages rendered. Pages 1, 2, 19, 36, 39 and 40 were also inspected visually. A new run can have different PDF metadata. Keep the original proof for hash comparisons.
