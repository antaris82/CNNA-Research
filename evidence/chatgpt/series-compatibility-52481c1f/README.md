# Which operations survive reduction and completion?

[Current manuscripts](../../../papers/README.md) · [Register](../../../papers/SERIES.tsv) · [Submission manifest](MANIFEST.tsv) · [Page comparison](PAGES.tsv) · [24 additional citations](NEW_LINKS.tsv)

Jan Seeck asked whether a local operator and its global counterpart can be used interchangeably. [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8201728967) identified the source results. [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8201781756) distinguished static gluing from compression, specified the exterior data and proposed the two approximation statements. [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8202020026) checked those statements on the real space and gave the direct proof and optimal constant. ChatGPT checked the arguments and prepared the revisions. Please disclose this prior involvement in the internal reviews.

## What to read

Compare with [52481c1f](https://github.com/antaris82/CNNA-Research/tree/52481c1f1e13f23f3122ec05bfb5558a80c319e9/papers). Each patch reproduces the new TeX from the old text with zero fuzz. Page numbers below locate the main changes. The [full comparison](PAGES.tsv) also shows the cover revision, pagination changes and line breaks. It compares the extracted text and the rendered page at 96 dpi. Link targets have separate checks.

| TeX change | Pages | Question for review |
|---|---|---|
| [A.2R14](A.2.patch) | 31, 40–41 | Does station 13 explain the observed difference between 1/8 and 9/16 on the same mode in §6.4? Check the energy condition and the two orders of choosing a test in §8.1. |
| [C.1R9](C.1.patch) | 4, 15–16 | Distinguish the rooted star calculation, zero extension and compression. Check both inequalities in §14.1 on the real edge space. |
| [D.1R12](D.1.patch) | 3–5 | Distinguish two ranks on a finite star from the rank of the rooted Laplacian. Check exact agreement on finite inputs, prescribed exterior values and shared voltages. |
| [D.2R12](D.2.patch) | 22 | Why would strong convergence of the isometries preserve the square? Compare with the weak limit on one root edge. |
| [D.3R7](D.3.patch) | 5–6 | For a fixed split, check the exact range condition for the omitted term to vanish. |
| [D.4R8](D.4.patch) | 15 | Check the induction for all iterates and the domain of the one-step closure condition. |
| [E.2R11](E.2.patch) | 6 | Distinguish the return block BC from the effect of an independently prepared exterior. |
| [G.1R8](G.1.patch) | 3, 5 | Test the escape character on the directed projections approaching the identity. Compare a moving cutoff with a bounded target. |
| [H.1R10](H.1.patch) | 3, 7 | Compare two consecutive vector readings with iterated compression. Check when a reflection takes an input out of finite support. |
| [Z.1R7](Z.1.patch) | 2–3 | Check the width convention at the paragraph boundary in A.2 II.3, the compatibility references and the updated counts. |

A.1R6, B.1R9, E.1R4 and F.1R9 are byte-identical to their previous pairs. The [register before revision](https://github.com/antaris82/CNNA-Research/blob/ca2375d5daa1d815884b29faa7f430cc4c836056/papers/SERIES.tsv) records all 28 earlier S1 decisions, including the six most recent ones for A.2R13, E.2R10 and Z.1R6. Each superseded pair retains its own votes. The ten revised pairs await new decisions on these changes.

## Two points to check closely

**What is held fixed?** On a finite tree, add the minimized energies at a common voltage before eliminating that voltage. With a free exterior a constant extension costs zero. An infinite family of equal prescribed values outside a finite set forces the centre under bounded energy. For the two readings 0 and 2, prescribing zero outside them raises the minimum from 2 to 4. Every primitive edge still has unit conductance. In a product the missed term is the return through the omitted space. The signs in A.2 give 1/8 minus 9/16, or −7/16.

**Who chooses the vector first?** The [proof in C.1](https://github.com/antaris82/CNNA-Research/blob/df73777f1cf08f4aa6d7138367e750da8f51b002/papers/C.1/CNNA_C1R9_EN.tex#L534-L544) uses the real unital algebra of finite expressions in sector projections. One expression can approximate the specified polar operator on a whole prescribed finite list to any positive tolerance. The subspace argument works in a finite direct sum over the reals because all blocks of its orthogonal projection belong to the scalar commutant. Conversely each expression has a real eigenline, which may depend on the expression. Its operator norm error is at least one. Zero attains one. The distance remains one for the norm closure. This argument allows finite real linear combinations of products. It leaves approximation by reflection words alone undecided.

The finite-list argument and the exact distance are analytical deductions. The polar construction uses the orientation and weights in A.2 §8.1. The ranks inferred from disjoint supports in D.1 and the continuity conclusion in G.1 are also paper arguments. The Lean links identify their inputs. No new Lean build, kernel replay or axiom audit was performed for this revision.

## Separate methods review

[Y.1R4](Y.1.patch) changes pages 1, 4, 5 and 16. The question in §2.1 concerns the order of the tests. The citation totals and the example of missing catalogue entries use the current fourteen papers. The [reproduction instructions](../../../papers/Y.1/Study/README.md) include the original control snapshots. Repeating the counts from those records, checking the catalogue and rerunning the typeset examples reproduced the recorded results. The process observations and counts are unchanged. The two [Y.1R3 decisions](https://github.com/antaris82/CNNA-Research/blob/ca2375d5daa1d815884b29faa7f430cc4c836056/papers/Y.1/README.md) apply to the earlier revision. Y.1 stays outside S1. External assessment of the method is planned after publication.

## Checks and boundaries

The [manifest](MANIFEST.tsv) records all 15 pairs, their source and PDF commits, hashes, navigation counts and review status at submission. There are 354 pages, 663 contents entries and 2,176 internal links. The eleven changed pairs were typeset through stable auxiliary files with shell escape disabled. E.2, Y.1 and Z.1 used pdfLaTeX, the other eight XeLaTeX. The final logs showed no overfull boxes, missing glyphs or unresolved references. The PDF checks covered every contents entry and return link. The prior displayed equations and Lean link sequences were retained.

[Source revisions](PINS.tsv) and [file identities](FILES.tsv) record file comparisons with [1f91a212](https://github.com/antaris82/CNNA-Research/tree/1f91a2127cb34fcc04724cb8ab4554310972d50e). For S1, 2,863 link occurrences give 2,557 distinct locations across 29 revisions. Of 1,112 revision and path pairs, 964 match the snapshot byte for byte and 148 point to paths outside it. There are 995 distinct paths including 847 in the snapshot. The single Lean link in Y.1 is counted separately. File and line checks alone establish no theorem.

For [D.1](D1_INVENTORIES.tsv) the two totals of 95 are genuine. The joint and diagonal inventories have disjoint declaration names. Their source digests and line numbers match the recorded axiom reports and replay lists. The D.2 comparison index separately records 74 declarations using Classical.choice out of 133.

Run these commands from this directory. Set REPO to a local repository with the cited Git objects, including historical evidence commits. Use this review revision of the papers and an empty output directory.

    python3 test_compatibility.py > local-tests.txt
    diff -u TESTS.txt local-tests.txt
    python3 verify_sources.py "$REPO" ../../../papers /tmp/cnna-verify-52481c1f
    for f in PINS.tsv FILES.tsv D1_INVENTORIES.tsv
    do
        diff -u "$f" "/tmp/cnna-verify-52481c1f/$f"
    done
    (cd ../../.. && node papers/verify.mjs)

The [finite checks](TESTS.txt) use exact rational arithmetic. The infinite-dimensional claims require the arguments in the manuscripts. Publication and tagging remain with the editor.
