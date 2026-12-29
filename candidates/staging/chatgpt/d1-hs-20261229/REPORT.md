# D1 · A native squared Hilbert–Schmidt error and a minimizing cut

Unsealed research supplement for Corollary 7.4. The path is `candidates/staging/chatgpt/d1-hs-20261229/`. This is a mathematical review request. A canonical claim, acceptance, production integration and publication are separate steps.

## Statement and scope

The source base is [0fb50768](https://github.com/antaris82/CNNA-Research/commit/0fb50768c95fcfe1fa6959bec778936311b8bd69). Its production Lean files agree with the manuscript base [d78726ea](https://github.com/antaris82/CNNA-Research/commit/d78726ea42cc091791aaee126b2063b10414bc37). The target is the [D1 version at 5f770d23](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/D1/CNNA_Paper_D1_EN.tex#L744-L767).

In namespace `LocalStar.Rootless.AdaptiveHS`, take an intrinsic positive predecessor b and q = b+1. The native index is `TreeN`. All cuts are the existing `OmegaCylinderDatum (succ b) w`. The cylinder values at leaves play no part in the projection. Every split retains all b modes at that vertex. Every other block is omitted, including the block at a leaf. Constant boundary data do not index these mean-free modes. All q children are present and each split has unit cost.

For any cut rooted at w, `real_hs_iff` identifies the unique real squared norm of the omitted diagonal action as the embedding of

$$
\frac{q}{(q-1)^2}\,\mathrm{p3crAdaptiveCollision}(T).
$$

The cylinder masses are absolute, even when w is nonempty. The full corollary takes w to be the empty word. `real_hs_optimal` quantifies over every positive b and every split budget s, constructs a balanced cut of cost s, proves the real squared norm for this cut and every competitor, and gives the inequality. The only other data are the native trees and their structural budget. [Two elaborated type tests](signatures.txt) include an existential minimum with no target value in its statement. Neither theorem has an error-identification premise.

## Reuse and dependencies

The native imports are `Phase3_0094.HaarCoordinateTrace`, `Phase3_0094.AdaptiveGreenBudget` and `Rootless_Global.G494RealSectorGlobalDirichlet`. The first gives the action of the actual inverse via `p3cr_haar_block_inverse_entry`. The second supplies the cut and collision. The last supplies the real limit infrastructure. The [593-file source map](checks/stock.tsv) records the source and local compiled dependency hashes. A new compilation may produce different binary hashes. Reproduce the source binding before comparing mathematical results.

A search of the native tree, comparisons, candidates and obligation catalogue found the following nearby targets.

| Prior work | Reused result or boundary |
|---|---|
| P95, CL-76 | The comparison theorem [conditional_hs_optimal](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/AdaptiveCut/AdaptiveOptimum.lean#L297-L312) takes hE. Its existing proof and signature are untouched. |
| P96, CL-84 | The comparison realization supplies an interpretation on the closed span of the embedded mean-free core. The present theorem constructs and computes the native diagonal coordinate action. |
| AdaptiveTail at e4b806a0 | [cut_tail](https://github.com/antaris82/CNNA-Research/blob/e4b806a03df50f9d20ecb75dbc193897f5f66d22/candidates/staging/chatgpt/contrast-haar-20261229/lean/AdaptiveTail.lean#L49-L68) counts finitely many relative levels at each leaf. The new proof uses a single absolute depth exhaustion and all masked finite subsums. It has no dependency on sieve arithmetic. |
| CL-154 and CL-372/373 | Prepared outlet history and arithmetic applications are distinct problems. No change of their status is requested. |

## Derivation and countercheck

Jan Seeck is editor. ChatGPT authored these Lean modules and checks. Claude proposed the original omitted-mode summation in [F4](https://github.com/antaris82/CNNA-Research/blob/d18706b52e0611ee429d194ddeba5519cda2e99f/evidence/claude/cnna-paper-d1-full-a81b14b3/PRUEFUNG_D1.md). Dot independently assessed that argument and the finite relative cutoff in [the previous review](https://github.com/antaris82/CNNA-Research/issues/91#issuecomment-8178121068). Disclose ChatGPT and Claude for provenance and use Dot for independent mathematical verification of the full extension. No self-acceptance is claimed.

1. `CutOperator` descends through a cut, repeating an atom below a leaf. It applies the inverse matrix to a vector and subtracts its action after projection. Every block is scalar. Only after this step are standard orthonormal coordinates used. The simultaneous change of coordinates inside a fibre leaves the scalar map and its all-or-zero projection unchanged. The nonorthogonal pivots themselves are never counted as unit vectors.
2. `CutBalance` proves that the energy already counted through absolute levels below N plus the factor times the remaining collision at the frontier equals the factor times the original collision. The frontier is nonnegative and at most the initial cylinder mass squared times q to the power −N. This works even when the frontier crosses unexpanded parts of the cut.
3. `CutLimit` proves dyadic convergence. A finite column test may keep an arbitrary subset of the b indices at each word below any finite depth. Such tests are bounded by the unmasked sum. Full sections themselves occur among the tests, proving leastness of the upper bound without assuming a supremum principle or an error function.
4. `CutBest` compares each mass p with consecutive possible masses u and v. The product (p−u)(p−v) is nonnegative. At a fixed split count the leaf count is fixed. Equality at both endpoints yields the comparison. `CutBudget` proves existence by finding a shallow leaf or shifting the admissible depth band. This covers budget zero.
5. `CutReal` constructs the inverse and the orthogonal projection on real coefficient families and computes their residual. It transports every finite column test before taking the least upper bound in `TreeR QStar`. `CutSpace` proves the three maps preserve square summability using domination of every finite tail test.

The [independent rational controls](check_hs.py) enumerate 10,191 ordered full cuts, 66,188 absolute section tests, 21 budget minima and 1,840 masks. They include 46 dense finite matrices built from differences of conditional expectations. A nonorthogonal two-dimensional pivot chart gives a counterexample to taking the raw sum of squared entries for a nonscalar operator. Retaining leaf blocks or just one coordinate from a larger block changes the problem. These finite controls supplement the proofs.

## Primary sources

The statements use the repository's original definitions of the [inverse block](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0094/HaarCoordinateTrace.lean#L8-L17), [adaptive collision](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0094/AdaptiveGreenBudget.lean#L36-L54), dyadic convergence and real least upper bound. The cited manuscript, comparison theorem and review give the historical scope. The native calculation is self-contained relative to the imported project modules. No priority claim or external classification is made.

## Implementation and build evidence

Seven new modules, 60 theorems and 95 named declarations including definitions and abbreviations. Lean 4.35.0 was run in a separate directory with a source-matched stock and warnings as errors. All seven fresh compilations and kernel replays passed. The 95 axiom queries returned eight empty sets, 67 with only `Quot.sound` and 20 with `propext` and `Quot.sound`. See [commands](checks/build.log), [kernel](checks/kernel.log), [axioms](checks/axioms.log), [theorem signatures](checks/signatures.log), [index](checks/native.tsv) and [controls](checks/examples.log).

From a disposable checkout of this review branch with the project toolchain, these commands build the required native imports and run the isolated checks. A trusted matching native stock exposed via LEAN_PATH can be used instead of the first command. The direct author run used the latter route.

~~~bash
D=candidates/staging/chatgpt/d1-hs-20261229
lake build $(python3 "$D/replay.py" --targets)
out=$(mktemp -d)
lake env python3 "$D/replay.py" "$out"
python3 "$D/check_hs.py" > "$out/examples.log"
for f in build.log kernel.log axioms.log native.tsv signatures.log examples.log
do
    cmp "$D/checks/$f" "$out/$f" || exit 1
done
~~~

## Result and remaining obligations

The squared error and its minimization are proved natively in the mean-free diagonal coordinates. The native construction does not assert an isometry of that space with all of Ω or a norm theorem for a nondiagonal compression. No Mathlib build, complete production rebuild, proof of general basis invariance in an arbitrary Hilbert space, or classification of all minimizers is claimed.

## Integration and paper placement

D1 §7.3, Corollary 7.4. Keep source review separate from catalogue acceptance. For candidate integration the proposed order is CutOperator, CutBalance, CutLimit, CutBest, CutBudget, CutReal and CutSpace. Add no production imports until the normal claim, seal, independent check and release steps have succeeded.
