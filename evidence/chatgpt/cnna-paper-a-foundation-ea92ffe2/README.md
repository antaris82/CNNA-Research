# CNNA Paper A · Foundation

**Reconstructing Arithmetic from Finite Words. A Formal Study of Methods and Limits**

Jan Seeck (editor) · English manuscript · 29 December 2026

[Read the paper](CNNA_Paper_A_Foundation_EN.pdf) · [Standalone XeLaTeX source](CNNA_Paper_A_Foundation_EN.tex) · [Result index](audit/results.tsv) · [Lean links](audit/anchors.tsv)

This is the Foundation volume of Paper A. The companion [Paper A · Why?!](https://github.com/antaris82/CNNA-Research/blob/ea92ffe21dfcae811c7cb44f69da6bea43f00f00/evidence/chatgpt/cnna-paper-a-handedness-a8409e63/CNNA_Paper_A_EN.pdf) studies the rootless construction. The starting object here is the rooted word tree. The edition retains the historical designation F0 for the [original manuscript](https://github.com/antaris82/b-ary_tree/tree/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper) of 15 October 2026.

This branch adds an editorial draft and the author's verification records. The checks were run by OpenAI ChatGPT. Independent review of this edition is pending. No production Lean file, canonical catalogue event, earlier manuscript or review decision changes.

## How to read the links

The teal captions beside a proof open the relevant definition or theorem at its exact source lines. On page 51 the first column links to each of the 25 statements and the last column opens the principal declaration. Some statements combine several results. For instance, Corollary 8.2 uses both the field isomorphism and order preservation. The unary exclusion of minus one is a deduction in the text.

The 18 sections, 89 supporting discussions and equation numbers 1 to 15 retain their historical order. The title page illustrates two word orders with the same count. Page 47 compares empty, inhabited, unary, finite and countably infinite alphabets. Appendices B and C give the current verification scope and the result index. The source includes the bibliography and the diagram.

| Evidence | Contents |
| --- | --- |
| [Results](audit/results.tsv) | Original theorem and proof locations, current pages and TeX lines, principal declarations and additional proof links |
| [Topics](audit/topics.tsv) | All 89 supporting discussions with page numbers in both editions |
| [Correspondence](audit/correspondence.tsv) | All 252 numbered references and the 37 additional entries on bilinearity and projections in the [original register](https://github.com/antaris82/b-ary_tree/blob/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper/docs/proof_correspondence.md) |
| [Source links](audit/anchors.tsv) | 492 occurrences in reading order, 417 distinct declarations in 58 modules, with captions, locations and axiom profiles |
| [Source comparison](audit/sources.tsv) | 64 historical modules matched by name and content digest. 58 are byte-identical and six have changed |
| [Build](audit/build.log) and [kernel](audit/kernel.log) | Fresh targeted Lake build and per-module replay for the [68 native sources](audit/modules.tsv) |
| [Elaborated signatures](audit/signatures.log) and [profiles](audit/profiles.tsv) | Types and transitive axiom dependencies of 1,964 indexed declarations, including 1,490 theorems |
| [Document checks](audit/document.log) and [catalogue](audit/catalogue.log) | PDF and TeX consistency, source bindings and catalogue coverage |

## Sources and scope

The editorial parent is [ea92ffe2](https://github.com/antaris82/CNNA-Research/tree/ea92ffe21dfcae811c7cb44f69da6bea43f00f00). All native links use [d78726ea](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37). The two revisions have identical Git trees for Foundation and Research, and identical toolchain, Lake configuration and manifest. The four modules added to the 64-module comparison are Foundation.WordAlgebra, TreeAnalysis.RayDecisionPrinciples, TreeAnalysis.RayEncodingSymmetry and TreeAnalysis.RayFiniteStageCriterion.

The native project uses [Lean 4.35.0](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/lean-toolchain) and [no external Lake packages](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/lake-manifest.json). The [separate continuum comparison](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/lakefile.toml#L1-L12) requires the native package and Mathlib v4.35.0. Its results lie outside this replay.

The proof text distinguishes recursion on the first unary word from the derived identities in (1). Theorem 9.3 spells out the total inverse convention and additive cancellation. Proposition 11.1 separates witnessed disagreement from the double-negated conclusion under decidable letter equality. The chart and automorphism sections state their corresponding assumptions. The text also identifies the logical strength of ray decisions and distinguishes existence of a two-point supremum from approximation data.

The compiler index used here is the public, named selection in the generated .ilean declaration tables, excluding private and notation entries. It is not a census of all kernel constants. Among the 417 linked declarations, 245 use no axioms, one uses only propext, 120 use only Quot.sound and 51 use both. No checked dependency includes Classical.choice or sorryAx. Logical principles supplied as theorem arguments remain hypotheses.

All 68 module paths and hashes match the native catalogue. Of the 417 declaration names, 346 have identical recorded line ranges and 22 have the same end but an earlier start in the catalogue. The other 49 lack a matching native anchor ID. Their links use the Lean source index and were checked against elaborated signatures. A paper link carries no catalogue approval. The full review database rebuild exceeded available memory. The reproducible catalogue check below applies just the catalogue events to the verified snapshot in a temporary directory. It does not replay review decisions or grant a release.

## Reproduce the checks

Set PAPER to the absolute path of this directory. From a clean CNNA-Research checkout at d78726ea42cc091791aaee126b2063b10414bc37, run the following with Lean 4.35.0 and Python 3.

```bash
set -eu
OUT="$(mktemp -d)"
LEAN_NUM_THREADS=2 lake build +TreeFoundations +TreeAnalysis \
    +TreeAnalysis.RayDecisionPrinciples +TreeAnalysis.RayEncodingSymmetry \
    +TreeAnalysis.RayFiniteStageCriterion
lake env python3 "$PAPER/replay.py" "$OUT"
cmp "$PAPER/audit/profiles.tsv" "$OUT/profiles.tsv"
cmp "$PAPER/audit/signatures.log" "$OUT/signatures.log"
python3 "$PAPER/check_catalogue.py" > "$OUT/catalogue.log"
cmp "$PAPER/audit/catalogue.log" "$OUT/catalogue.log"
```

The checker can replay imported modules as well as a target. Kernel log order can vary between runs. The script requires the named replay in each invocation. The two local runs agreed byte for byte on the signature and axiom files.

For the supplied PDF use Python 3 with PyMuPDF (tested with 1.26.6). With the native checkout as the current directory and F0 set to the root of b-ary_tree at 402f8eb9f724ab6bcdadc884c2a739bef78705ce, run the following.

```bash
python3 "$PAPER/check_paper.py" "$PWD" "$F0"
(cd "$PAPER" && sha256sum --check SHA256SUMS)
```

Omit both directory arguments to check the packaged PDF, TeX and evidence alone. The program compares destinations to the source records. It does not depend on live HTTP responses from GitHub.

To typeset a local copy, use XeLaTeX with Latin Modern, Latin Modern Math and standard TeX Live packages. The page register describes the supplied PDF. Other font or package versions can change pagination.

```bash
mkdir -p "$OUT/typeset"
cp "$PAPER/CNNA_Paper_A_Foundation_EN.tex" "$OUT/typeset/"
cd "$OUT/typeset"
for pass in 1 2 3
do
    xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode CNNA_Paper_A_Foundation_EN.tex
done
```
