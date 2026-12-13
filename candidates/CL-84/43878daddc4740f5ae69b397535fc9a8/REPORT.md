## Statement and scope

CL-84, P96; claim base `99cda661acd67ec07c8dcb57f9926efed431e860`. For natural arity $q>1$ set $\lambda_n=(q-1)q^n$ and use the explicitly indexed level fiber of size $\lambda_n$. On the real square-summable coefficient space the inverse is the diagonal bounded multiplier by $\lambda_n^{-1}$. On an arbitrary real Hilbert carrier with a supplied complete orthonormal basis indexed by these modes, the conjugate is positive, symmetric, compact and is the unique continuous map with the specified basis action.

Cutting off levels $n\ge N$ gives error in operator norm exactly $\lambda_N^{-1}$; a unit coefficient at level $N$ attains the bound. The squared basis norms sum to $q/(q-1)^2$, while the basis norms are not summable. Standard positive compact diagonal criteria identify those endpoints with the Hilbert–Schmidt norm squared and failure of trace class; the Lean statements are explicit series predicates, not an imported Schatten-ideal API. On the weighted form domain, $\lambda_N\mathrm{mass}_{\ge N}\le\mathrm{energy}_{\ge N}$.

## Reuse and dependencies

The classical candidate is isolated in the owner-assigned Mathlib comparison layer. It uses existing `lp`, `HilbertBasis.repr`, continuous linear maps, finite sums of rank-one maps and `isCompactOperator_of_tendsto`. On the native side it imports `Phase3_0091.SpectralCut`, `Phase3_0095.HaarFullMatrix` and the existing `Bridge.NumberEvaluation` evaluator, not new copies of native data. `native_rate`, `native_multiplicity` and `native_inverse_rate` connect the actual coefficients to the comparison. `native_ball_inverse_trace`, `native_square_prefix` and `native_finite_cutoff` transport the named finite laws. Native ball depth $N$ is inclusive; the comparison truncation `through q N` is exclusive.

## Derivation and countercheck

Pointwise domination gives boundedness on square-summable coefficients. Each cutoff factors as a finite sum of operators through a scalar; the tail has the proved norm estimate and tends to zero, giving compactness by norm closure. In the coefficient model the unbounded energy operator has the domain $\{x:(\lambda_{\ell(i)}x_i)_i\in\ell^2\}$, distinct from the weighted form domain. Two inverse identities and the inverse image's domain membership are checked. The norm, second moment, and first moment are separated: multiplicity cancels the inverse power exactly in the first moment but leaves a geometric series in the second. Neither a finite trace nor mere compactness implies finite trace on the limit. The calculation does not create an orthonormal basis out of finite pivot coordinates.

## Primary sources

R. Schatten and J. von Neumann, [*The Cross-Space of Linear Transformations. II*, Annals of Mathematics 47(3) (1946), 608–630](https://doi.org/10.2307/1969096), bibliographic record checked. Their [contemporary AMS announcement, abstract 22, pp. 67–68](https://www.ams.org/journals/bull/1946-52-01/S0002-9904-1946-08505-5/S0002-9904-1946-08505-5.pdf#page=9) situates the finite trace norm in the operator-ideal setting. The explicit diagonal proof does not depend on importing that paper's results into Lean, and makes no novelty claim about operator ideals.

## Implementation and build evidence

Four adjacent candidate modules under the pinned Lean 4.35.0 / Mathlib v4.35.0 comparison package (Mathlib Git `56a005855ea17e0b0958f73ec801ae140b0a1679`). `native-target-build.log`: three registered native targets, 534 jobs; `bridge-target-build.log`: targeted `Bridge.NumberEvaluation`, 1039 jobs including dependency/cache work. `build.log`: all four isolated candidates built by `lake env` under the comparison project; candidate objects reside only in a disposable directory added to `LEAN_PATH`. To replay, compile each file in logged order with `--root` set to the candidate directory, and place the generated candidate objects in a scratch directory prepended to `LEAN_PATH`. `axioms.log` probes 54 public declarations and uses only the allowed comparison axioms (propext, Classical.choice, Quot.sound). No full build or package pin changes.

## Result and remaining obligations

Resolved: the conditional operator, two exact inverse laws on the coefficient domain, compactness, sharp operator cutoff, form-domain mass–energy inequality, and finite native scalar bindings. Not resolved: realizing the required complete orthonormal eigenbasis and equality of the actual unbounded operator domain on a named classical completion of Ω-Response. This is now separately tracked as blocking child `CR-dot-1ec095f6936849de88ffe0fa991a4a85`. It is not CL-55's primitive group closure. Do not mark the unconditional Ω assertion or the parent closed before the child is discharged.

## Integration and paper placement

Part D1, P96. Keep these sources in the comparison package and keep the finite native claims in their existing native modules. A paper statement can use the conditional theorem only with its basis/compatibility assumptions visible; this candidate does not justify unconditional paper release. Independent verification and integration are pending.
