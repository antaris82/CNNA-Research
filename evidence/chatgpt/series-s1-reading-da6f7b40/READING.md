# Reading record · Evidence and open editorial questions

## Checks of the sources

* Both inventories in D.1 contain 95 distinct declaration names. Their intersection is empty. The [joint supplement](https://github.com/antaris82/CNNA-Research/tree/e4b806a03df50f9d20ecb75dbc193897f5f66d22/candidates/staging/chatgpt/contrast-haar-20261229) contains 14 modules and the [diagonal estimate](https://github.com/antaris82/CNNA-Research/tree/de86908bf8c9a6125a4049d9371f3a1625be7dad/candidates/staging/chatgpt/d1-hs-20261229) contains seven. The counts for no axioms, Quot.sound alone and Quot.sound with propext are respectively 4/53/38 and 8/67/20. [The inventory](D1_INVENTORIES.tsv) joins the supplied axiom logs to declaration names, source hashes and lines. The module names were checked against the existing replay logs.
* The [parent chain](ANCESTRY.tsv) places 529867eb five first-parent edges before 1f91a212. [Dot confirmed the correction](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8200837602). For D.3 and D.4, each set of 53 cited file paths at 529867eb is byte-identical to the comparison tree. The additional citations at 7ccf5859 are counted separately in [PINS.tsv](PINS.tsv). Counts by paper can overlap.
* C.1 Appendix I.2 and D.2 §21 use Lean Nat in supplementary work. The [D.2 index](https://github.com/antaris82/CNNA-Research/blob/197447d22d69ee99d2ce36a319e7081ce75b106b/evidence/chatgpt/series-s1/D2/anchors.tsv) marks 74 of 133 distinct declarations with Classical.choice. All 133 names occur in their cited line ranges. The six files are outside the comparison tree. These comparison results receive no native status here.
* The 68-module A.1 check is inherited evidence. The rational step $(2,6,1)$ in E.2 is a paper proof. Y.1 is a methods study with no additional mathematical thread in S1.
* The exact rational tests in [verify_sources.py](verify_sources.py) cover 255 successive widths, 255 weight prefixes and 20,100 choices of a numerator and a positive denominator for the depth exercise below. These are sample checks.

## Cross-references read in context

| Question | Location used to resolve it |
|---|---|
| B.1 §13, limiting pair | F.1 §5 gives the moment calculation yielding $7/10$ and $3/10$. |
| Apparatus in D.3 §6 and D.4 §2 | E.1 §§1–3 gives the apparatus assumptions. |
| D.1 §10.2, former reference to E | The binary identity is in E.2 Proposition 2.1. |
| Input to the F.1 calculation | D.1 §9.4. |
| G.1 §8, local width | Z.1 §1.1 records $q=b+1$ there. |
| Pair-LLPO | B.1 §4.1 and D.2 Appendix I.6. |
| E.2, obsolete label D13 | No remaining occurrence in the selected text. |
| Stations and paper letters | A.2 p. 1 and Z.1 §1. |
| The angle in A.2 | The corollary in §6.4 and the reference in §8.4 now share an explicit amplitude convention. |
| The two remaining issues from the external reading | A.2 §8.4 and the D.3/D.4 ancestry check above cover them. |

## Literature checks for the reading report

These are targeted checks of primary texts. They carry no independent certification of the papers' proofs.

* [Lu, Tjoa and Cirac](https://arxiv.org/abs/2607.07857), author list and scope of the abstract.
* [Ai et al.](https://arxiv.org/pdf/2603.26251), Theorem 1.2 on stretching a single edge.
* [Ouaknine and Worrell](https://www.cs.ox.ac.uk/james.worrell/simple-eff.pdf), Corollary 6, including the unit-modulus and inequality assumptions.
* [Neumaier and Stör](https://www.mdpi.com/1099-4300/28/11/1265), §§3.5, 4.2–4.5 and 5, especially MI1 and MI2 in §4.3 and Theorem 1 in §4.4.

## Suggestions for a later edition

These are editorial leads. They leave the eleven unchanged S1 texts and the six questions on A.2 p. 41 intact.

* A.1 §7.4 offers a short exercise with a solution. Write a rational as $a/D$ with $D>0$ and take $t=1+|a|$. The three unary depths $t+D+a,t+D,t$ are positive. Their consecutive differences are $a,D$. They are pairwise distinct exactly when $a$ differs from both $0$ and $-D$. Conversely either excluded value forces a repeated depth. This gives the two exclusions $0,-1$ under the distinctness condition. No new Lean result is claimed.
* For two further starting questions, see A.1 §11.6 on basic balls of the constructed real line and C.1 §15 on contrasts reachable under a prescribed schedule.
* Explain the F.1 §5.1 rotor with the [ordered relative rotation](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0269/OmegaTransfer.lean#L106-L109). Relate the coupling letters in E.2 and F.1 only for the corresponding donor comparison. For the D.2 and H.1 star gains, align the port counts first.
* Align labels for a reference vertex after checking each use. Give the manuscript and Lean names for the constructed rationals side by side. Keep the distinction between an isometry of real planes and a physical identification in the discussion of photonics. The latter requires choices of preparation, orientation, transport and readout.
* The paper-by-revision table is available in this packet. A shorter version can be considered for Z.1.
