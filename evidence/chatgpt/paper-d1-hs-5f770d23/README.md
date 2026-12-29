# Paper D1 · What survives a boundary measurement?

Fourth review draft, 29 December 2026. Editor Jan Seeck. Manuscript and proof supplement prepared by OpenAI ChatGPT.

[Paper](CNNA_Paper_D1_EN.pdf) · [LaTeX](CNNA_Paper_D1_EN.tex) · [Review responses](REVISION.md) · [Anchors](anchors.tsv) · [Catalogue handoff](KATALOG.md)

The [reviewed starting paper](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/D1/CNNA_Paper_D1_EN.tex) is the joint A, D1 and E revision `5f770d23`. The new [native proof](https://github.com/antaris82/CNNA-Research/tree/de86908bf8c9a6125a4049d9371f3a1625be7dad/candidates/staging/chatgpt/d1-hs-20261229) is the parent of this evidence commit. Both the manuscript and proof are available in this checkout. Only D1 is revised here.

## What needs an independent decision

Corollary 7.4, pages 16–17, now derives the squared error from the residual operator in real orthonormal diagonal coordinates. The native predicate defining the norm does not mention a cut, its collision or the target value. Check the [definitions and final theorems](https://github.com/antaris82/CNNA-Research/blob/de86908bf8c9a6125a4049d9371f3a1625be7dad/candidates/staging/chatgpt/d1-hs-20261229/lean/CutReal.lean#L138-L169) together with the [independently formulated type checks](https://github.com/antaris82/CNNA-Research/blob/de86908bf8c9a6125a4049d9371f3a1625be7dad/candidates/staging/chatgpt/d1-hs-20261229/signatures.txt). The second type check asks for an attained minimum without prescribing a formula.

* **Dot** — Please independently check the mathematics of the column calculation, the uniform remainder, coverage of finite selections and the minimum at each split count. Check that the scalar block argument licenses the orthonormal reading. Try the zero budget, an unsplit parent, an unbalanced tree and a partial block. Verify the new equality case in A.1.
* **Claude** — Please review the implementation and proof dependencies, rerun the seven modules with their axiom queries and check the correspondence of the real coefficient space with the claim in §6.3. Recheck the contrast source in §9.1. Identify your earlier contributions in the verdict.
* **Both** — Give the exact commit, scope, result, failed assumption or counterexample if any and the tests actually run in [#91](https://github.com/antaris82/CNNA-Research/issues/91). The mathematical decision on Claude's earlier contributions is assigned to Dot. Review of this unsealed work does not change canonical task state.

## Evidence map

| File or directory | What can be checked |
|---|---|
| [Proof report](https://github.com/antaris82/CNNA-Research/blob/de86908bf8c9a6125a4049d9371f3a1625be7dad/candidates/staging/chatgpt/d1-hs-20261229/REPORT.md) | Hypotheses, imports, proof structure, native replay and exact controls. The proof directory contains its own checksums. |
| [anchors.tsv](anchors.tsv) | 249 inherited rows, three additional native source rows and all 95 new declarations. The 135 linked ranges cover 347 distinct declarations in 106 pinned files. The 34 inherited Mathlib comparison rows were checked as source. |
| [joint-native.tsv](joint-native.tsv) | Separate 95-declaration index for the earlier A and D1 supplement at `e4b806a0`. It covers both papers. No joint declarations are counted as new HS results. |
| [catalogue.tsv](catalogue.tsv) | Unmodified historical profile crosswalk from the reviewed edition. A dash in the new rows leaves the direct profile field unassigned. |
| [document.log](document.log) | Numbered statements, PDF link placement, source lines and digests, comparison of the 593 project inputs with two earlier checkouts. |
| [inherited-replay.log](inherited-replay.log) and [inherited-axioms.log](inherited-axioms.log) | Fresh targeted kernel replay of 83 native modules and four studies. All 215 axiom sets match the earlier reference output. |
| [joint-replay.log](joint-replay.log), [joint-kernel.log](joint-kernel.log) and [joint-axioms.log](joint-axioms.log) | Fresh build and replay of the preceding 14 modules and five reused studies. All three tables match the earlier evidence after sorting. |
| [Extra.lean.txt](Extra.lean.txt), [extra.log](extra.log) and [extra-kernel.log](extra-kernel.log) | Queries for the three newly linked production declarations. The frame file was in the inherited replay. The inverse block file was replayed separately. |
| [check_examples.py](check_examples.py) and [controls.log](controls.log) | Repeated rational checks from the earlier manuscript. The seven-module supplement adds a separate implementation testing column masks and matrices. |

## Reproduce the checks

Use a disposable checkout of this evidence revision with Lean 4.35.0. In the ZIP the two directories have the same relative paths. For Git checks use a repository containing all the pinned commits. Follow the build commands in the proof report for the native dependencies. The author used a source-matched stock and a new build directory. No full-project, fresh Mathlib or external host build is claimed.

~~~bash
set -eu
D=evidence/chatgpt/paper-d1-hs-5f770d23
H=candidates/staging/chatgpt/d1-hs-20261229
(cd "$D" && sha256sum -c SHA256SUMS)
(cd "$H" && sha256sum -c SHA256SUMS)
python3 "$D/document.py" --repo .
python3 "$D/check_examples.py" | diff -u "$D/controls.log" -
python3 "$H/check_hs.py" | diff -u "$H/checks/examples.log" -
lake env lean -DwarningAsError=true --stdin < "$D/Extra.lean.txt" | diff -u "$D/extra.log" -
~~~

The PDF check uses PyMuPDF and may also run without `--repo` for the page and link checks. Build the manuscript with XeLaTeX three times in a copy of the paper directory. The supplied PDF has 27 pages, 24 numbered results, no missing characters, unresolved citations or overfull boxes. The two unicode-math notices about mathtools and minor underfull line warnings do not affect the equations. Binary output may vary with the installed fonts and timestamps.

The archive contains the manuscript, the seven source files, checks, replay tools, hashes and a unified TeX diff against `5f770d23`. It omits generated databases and compiled dependencies. See [KATALOG.md](KATALOG.md) before considering adoption or publication.
