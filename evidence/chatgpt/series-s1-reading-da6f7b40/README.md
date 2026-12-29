# Why?! and How?! · Reading review

This packet compares the [previous selection](https://github.com/antaris82/CNNA-Research/tree/da6f7b40b7432f94da6e6fda48949b0d684fa933/papers) with the three new [S1 pairs](https://github.com/antaris82/CNNA-Research/tree/3f6f4a52b76a0b089fb901c4eac2af99254b900d/papers) and the separate [methods pair](https://github.com/antaris82/CNNA-Research/tree/2778863742bcf7deface6e45431e8e519005f9b4/papers/Y.1). The [register](../../../papers/SERIES.tsv) preserves the votes on the earlier versions. Eleven S1 pairs are unchanged. The four revisions await independent review. The editor decides on publication and tagging.

| Paper | Pages to check | Source comparison |
|---|---|---|
| [A.2R13](https://github.com/antaris82/CNNA-Research/blob/3f6f4a52b76a0b089fb901c4eac2af99254b900d/papers/A.2/CNNA_A2R13_EN.pdf) | 2, §2.1, §§8.1–8.4, 41 and Appendix II.3. Several questions lead to the method in Y.1. The proof on the whole real edge space now precedes the obstructions. | [A.2](A.2.patch) |
| [E.2R10](https://github.com/antaris82/CNNA-Research/blob/3f6f4a52b76a0b089fb901c4eac2af99254b900d/papers/E.2/CNNA_E2R10_EN.pdf) | §5.3, p. 14. The status of the extension agrees with the integrated results. | [E.2](E.2.patch) |
| [Z.1R6](https://github.com/antaris82/CNNA-Research/blob/3f6f4a52b76a0b089fb901c4eac2af99254b900d/papers/Z.1/CNNA_Z1R6_EN.pdf) | §1.1, p. 2. Width indices, retention amplitude and retained energy. Keep the table and subsequent headings with their text. | [Z.1](Z.1.patch) |
| [Y.1R3](https://github.com/antaris82/CNNA-Research/blob/2778863742bcf7deface6e45431e8e519005f9b4/papers/Y.1/CNNA_Y1R3_EN.pdf) | 1, 2, 4 and 6. Part One turns a question into a test. Part Two examines the checking process. The limits of the invitation in §12 still apply. | [Y.1](Y.1.patch) |

## What is global?

For a specified orientation and a unit vector of nonnegative successor weights with at least two positive entries, the shift on the whole real edge Hilbert space is an isometry. The adjoint powers converge strongly to zero. This proves injectivity of the skew generator. The map sending $Hx$ to $Kx$ extends by density to the orthogonal polar factor $J_0$ with $J_0^2=-I$. No bounded inverse of $H$ is required. With $i=-J_0$ one has $K=-iH$. For fixed $K$ the positive generator condition fixes the sign. Reversing $K$ reverses it.

The [weight rule](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/knowledge/reports/PAPER_H/triple/GLOBAL_TIME.md#L9-L23) concerns generator coefficients. Primitive edge conductances stay equal to one. The [polar proof](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/knowledge/reports/PAPER_H/triple/GLOBAL_TIME.md#L45-L55) and the [shift decomposition](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/knowledge/reports/PAPER_H/omega_regime/CNNA_Omega_Regime.md#L175-L207) are analytical results. The [harmonic cut test](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/knowledge/reports/PAPER_H/triple/LOCALITY.md#L1-L9) concerns compatibility with a specified measurement. Existence alone does not imply that compatibility.

| Construction | Carrier and square | Evidence |
|---|---|---|
| Ordered projections in A.2 | $J^2=-I_V$ on the two-dimensional image $V$ for the active pair. For $(2,3,1)$ the unnormalised square on $V$ is $-7I_V/64$. | A.2 Theorem 5 and proof of Theorem 6 |
| Paired realization | $J^2=-I$ on the named pair space | [p3h_pair_J_square](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0008/PairSpace.lean#L189-L196) |
| Extension through the pair projection | $J_{\rm ext}^2=-P$ on the full completion | [p3bd_global_J_square](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0054/GlobalProjectorMap.lean#L101-L112) |
| Polar factor of the weighted shift generator | $J_0^2=-I$ everywhere on the real edge Hilbert space | A.2 §8.1, analytical proof above |

The [register and cut obstruction](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0267/NoComplex.lean#L91-L99) has joint commutation hypotheses. No identification of the polar factor with the extension through the pair projection is used. The infinite-dimensional polar argument has no new Lean certificate here.

## Requested checks

The [six editorial items](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8200685231) have the following source checks.

1. For a fixed initial state, the [comparison theorem](https://github.com/antaris82/CNNA-Research/blob/a289477c3bd955d13f2642bae9fb41fff3df646c/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/ActualCompletion.lean#L121-L130) gives strong convergence at each fixed rational time. An operator norm estimate would require uniformity on the unit ball.
2. At the same width $q=b+2$, the transfer amplitude in A.2 §8.4 is the $a_q$ of §6.4.
3. The first occurrence in the body of A.2 §2.1 expands CNNA.
4. The [fixed record, sibling capture and donor reload modules](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265) support the status in E.2 §5.3.
5. The indices in A.2 Appendix II.3 and D.2 §19 give widths after adding two. D.4 §6 has the same shift of index. D.4 §8 and G.1 §8 use a different local convention.
6. For the same undriven step the retained fraction of energy is $a_q^2=1-\delta_q$. The general parameter in F.1 §5 remains free.

The editor also requested a broad invitation that allows the infrastructure to grow. A.2 p. 41 offers a route for questions and credit in a report. Y.1 §12 specifies what the present workflow supports. The example in Y.1 §2.1 links to the unchanged local results in A.2R12 and directly to the global analytical source. The closing link in A.2R13 points to the exact Y.1R3 PDF.

## Reproduction and limits

[Manifest](MANIFEST.tsv) · [Reading notes](READING.md) · [Paper and revision counts](PINS.tsv) · [File objects](FILES.tsv) · [First-parent history](ANCESTRY.tsv) · [D.1 inventories](D1_INVENTORIES.tsv)

* The four pairs were typeset in three passes. A.2 used XeLaTeX and the other three used pdfLaTeX. The final logs had no overfull boxes or unresolved references. All fifteen PDFs have 353 pages, 663 contents entries and 2,175 internal links in total. The changed pages were inspected as rendered pages.
* The fourteen S1 papers have 2,839 Lean links, 2,533 distinct source targets and 1,099 distinct revision and path pairs at 28 pinned commits. The comparison tree at [1f91a212](https://github.com/antaris82/CNNA-Research/tree/1f91a2127cb34fcc04724cb8ab4554310972d50e) contains identical blobs for 951 pairs. For 148 pairs the path is absent there and the evidence is at the cited revision. No present path has different bytes. Y.1 contributes one additional Lean link and is excluded from all S1 counts.
* The [study](../../../papers/Y.1/Study/README.md) was repeated against its two state records, catalogue, migration files and revised sources. Source filenames and digests changed. Counts and figures agree with the previous edition. The eight copied commands passed. The series verifier accepted 89 rows, 14 active pairs and no missing PDFs.
* With Git objects for the snapshot and all cited branches, run the following in this directory. The script checks source objects, line bounds and the indexed declarations. Compare its three TSVs with those here.

        python3 verify_sources.py /path/to/complete/checkout ../../../papers /tmp/cnna-source-recheck

This is a source and document review. The inputs include earlier axiom and replay records. Neither a fresh Lean build nor a new kernel replay was run. The review does not certify every interpretation of a cited line.
