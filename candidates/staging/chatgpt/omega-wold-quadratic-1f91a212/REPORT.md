# CNNA · Word orientation, the polar kernel and real quadratics

## Statement and scope

Private research draft against `antaris82/CNNA-Research@1f91a2127cb34fcc04724cb8ab4554310972d50e`. Lean 4.35.0. No claim or change ID was opened, sealed or integrated here. The detailed mathematics, estimates and distinctions between constructive and analytic results are in [the German research note](CNNA_Omega_Vorzeichen_1f91a212.md). The attached one-page English proposal is independent of the current S1 gate.

For every real quadratic with a witnessed invertible leading coefficient, the native development constructs both factors and proves the corresponding operator identity on every specified R252 path plane. It proves the exact strengths of several additional decisions already on monic quadratics. Given an isometry and its adjoint on the native completion satisfying the specified weighted coordinate identity, it computes rectangular Wold sums at actual edge units and proves the sign of a specified converging coefficient given the stated hypotheses.

## Reuse and dependencies

The exact native import closure is listed in `dependencies.tsv`. Direct external proof imports are `ConsolidatedR87.MetricComplexRoot`, `Phase3_0009.ComplexModule`, `Phase3_0013.SpectralOrientation`, `Phase3_0174.GenesisDtNOrientation` and `Phase3_0175.GenesisPolarKernel`. The original source definitions, including the tree, rotation coordinates, polynomial checker, logical principles and edge units, are reused. The native entry `LocalStar.Rootless.ffHistoryRawEntry` is unchanged.

The prior comparison candidate [2dc44a82](https://github.com/antaris82/CNNA-Research/tree/2dc44a82c4f9e066b179384fe06dc6b4576f478a/candidates/staging/chatgpt/c1-finite-list) uses a square root of an operator in Mathlib. It was inspected as a comparison and was not rebuilt here. The partial native square in `Phase3_0054.GlobalProjectorMap` has a projection on the right. Neither that statement nor a finite table at a single sibling family subsumes the new weighted edge calculation. The native square-root lemma from R87 applies to a real input by reflexivity. It was unnecessary to construct another square-root function.

## Derivation and countercheck

Antaris raised the question of the word orientation. The discussion supplied by the editor suggested the two positive parts of a real discriminant. Claude identified the existing rational array and proposed the Wold formula in [issue 76](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8212788862). Dot recorded a spectral verification and pointed to the earlier D.2 construction of the angle constant [in the follow-up](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8213059043). ChatGPT wrote all ten new modules, the alternative real-variable proof, the derivation for actual edge units, the algorithm on names and the executable checks in this package. No independence is claimed between the author and these checks. Neither prior comment reviews these new files.

The counterchecks include the exact zero at equal height, the nonzero sibling coefficient, a non-pure single-weight shift on the axis, signed and vanishing weights, coalescing roots, nonmonic and degenerate cases, and exact inequalities for finite approximants. `evidence/exact.json` records the case breakdown. Cases count inputs, not independent proofs. In the first external arithmetic test the row difference for the product with the minus sign was reversed. At the endpoint its correct value is positive. The test was corrected and rerun. No proof was changed to accommodate that comparison.

## Primary sources

The research note links the exact project definitions and proof lines, the forum discussion, the D.2 evidence revision and the paper revision. It uses Fred Richman, [The fundamental theorem of algebra, a constructive development without choice](https://msp.org/pjm/2000/196-1/pjm-v196-n1-p10-p.pdf), Pacific J. Math. 196 (2000), §5, especially pp. 224–225, to distinguish a completed multiset from a selected list. See also Robert S. Lubarsky and Fred Richman, [Zero Sets of Univariate Polynomials](https://arxiv.org/abs/1510.00732), 2015 preprint, abstract and introduction. The constructive argument explicitly requires rational approximation names. No general assertion of historical priority is intended.

## Implementation and build evidence

The proof modules are in `lean/`. Fully qualified names, source lines and axiom sets are in `evidence/surface.tsv`. Each module has its own kernel log. `Audit.lean` is a separate inspection program. It imports the Lean environment only for inspection. It is not in the proof import graph.

The following commands reproduce the isolated build with Python 3.11 or later and the pinned Lean tools on the search path. Execute from this directory. The supplied repository argument must identify a clean checkout of the specified base. Use a fresh temporary directory. If running under an elan proxy, select Lean 4.35.0 as the active toolchain for the isolated process as well.

```bash
set -eu
checkout=/absolute/path/to/CNNA-Research
test "$(git -C "$checkout" rev-parse HEAD)" = 1f91a2127cb34fcc04724cb8ab4554310972d50e
scratch="$(mktemp -d)"
python3 fresh.py "$checkout" "$scratch/native" 4 > "$scratch/fresh.log"
python3 replay.py "$checkout" "$scratch/native/lib" "$scratch/replay"
python3 -B exact_checks.py > "$scratch/exact.json"
cmp "$scratch/exact.json" evidence/exact.json
cmp "$scratch/replay/surface.tsv" evidence/surface.tsv
```

The run here used Python 3.12.16 on Linux x86-64. All final proof, replay and exact check commands exited with code zero. The first stage verifies hashes and invokes `lean -DwarningAsError=true -o ...` on all 1,021 source modules in dependency order. The second runs a temporary `lake build` for the new modules with warnings as errors, `leanchecker -v` for each module, and two axiom checks. It builds from the included source copies using a fresh temporary Lake project. It checks the imported CNNA module set against the hash inventory. Initial development runs with an incomplete import directory or missing Lean `.ir.sig` sidecars did not build. The final script brings in all needed sidecars. The direct axiom check now generates its imports from the full module list, including SignLogic.

The final run built 10/10 modules. All 165 explicit names, including 113 theorems, were checked using `#print axioms` and compared with the environment. The broader audit covers 368 declarations including generated auxiliaries. The only axioms used were `propext` and `Quot.sound`. The separate Python run completed 2,749 exact cases. See `evidence/summary.json`, `evidence/audit.log` and `evidence/print-axioms.log`. No full repository build or external host replay is claimed.

The English text and wrapper can be typeset with `xelatex A2_Preview.tex` twice in a configured TeX Live installation. The local run used XeLaTeX in XDV mode followed by xdvipdfmx. The research page is a separate layout check. The original manuscript and pagination were left intact.

## Result and remaining obligations

The native quadratic, scalar kernel identities, finite conditional Wold argument and logical equivalences are proved. The analytical global argument, including the identity with the dyadic angle constant, still needs native completion. The native arbitrary-degree results cover the synthetic division identity, the equivalence between a one-root and a full splitting theorem, and the finite descent selector with its explicit hypotheses. The moment identities, approximation arithmetic, passage to a tracked Cauchy limit and full splitting theorem still need formal proofs. The rational program demonstrates finite portions of this construction. It does not decide equality of arbitrary real roots.

## Integration and paper placement

This draft makes no change to the project, workflow, primitive conductances or current A.2. The suggested stock note for the comparison report is in `C1_Inventory_Addendum.md`. A later review may separate the quadratic and logical work from the Wold work, extracting `disc_surjective` and `sign_reduction` from WordSign so that the logical proofs have no dependency on the kernel. Any eventual native placement would require stable project module names, review of imports and catalogue bindings and a fresh run against the then-current base.
