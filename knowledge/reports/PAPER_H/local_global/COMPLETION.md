# Which regional updates define one step on the completed energy space?

[Native Lean draft](CompletionDynamicsDraft.lean) · namespace `LocalStar.Rootless.CompletionDynamics`

## The test

Fix the pin `p`. Let $H$ denote `OmegaHaarNamedEnergyCompletion p` and $D$ denote `r73HaarSqDist p`, the **squared** energy distance. Index each prescribed input by $i$ (for example a region together with a preparation). Supply an embedded input $x_i\in H$ and an output **name** whose class is $y_i\in H$. Input vectors need no prescribed representative. For every finite rational gradient packet supply an index realizing it. This last map is data, not an assertion of abstract density.

Then `LocalStar.Rootless.CompletionDynamics.regional_extension_iff` proves that a single nonexpansive map $T:H\to H$ satisfying $Tx_i=y_i$ exists exactly when

$$
D(y_i,y_j)\le D(x_i,x_j)\qquad\text{for all }i,j.
$$

Every strongly sequentially continuous map satisfying these prescriptions equals the extension. The proof permits nonlinear maps. The inequality must include pairs from different views, even in the absence of an exact overlap. Its diagonal case for two labels of the same input forces the outputs to agree by `LocalStar.Rootless.CompletionDynamics.cross_same_input`. This implication requires no coverage. If a pair violates the inequality, the obstruction applies to nonexpansive extensions. Distinct outputs for the same input obstruct every single-valued extension.

These prescriptions test **full embedded output vectors**. A projection of a global output onto a regional subspace gives a different problem. In particular two distinct readouts of one input do not themselves contradict the test. For a regional orbit to stay a restriction at all steps its successor must again be an input with the prescribed embedding, or an invariant sector must be proved separately. The theorem supplies neither an identification of clock ticks nor a prescription for choosing them.

## Passage from finite gradients to named limits

1. A `Packet` consists of a duplicate-free finite edge list and a rational potential with zero drop outside it. The potential is a function on all nodes. Finite support concerns the gradient. Neither the arity of the underlying tree nor the set of possible views has been truncated. G591 supplies the actual named embedding via `r163FiniteRationalCompletion`. Two packet descriptions may represent the same pinned vector.
2. `LocalStar.Rootless.CompletionDynamics.sample_error` and `sample_converges` recover packets from an arbitrary supplied energy name $A$ using its G545 truncation data. The squared error at precision $j$ is at most the native $\varepsilon_j$. The finite-cut argument follows the rational approximation and triangle estimates in Phase3_0088, NamedGalerkinDensity. No Galerkin sector hypothesis enters it.
3. For nonexpansive prescribed outputs, `image_cauchy` supplies the modulus $k\mapsto k+2$ by the squared-distance triangle estimate and `omegaRealFourEps_shift`. G548 takes a diagonal of **names**. G291 and G306 give strong convergence of differences and energy convergence from explicit supremum data. These yield `LocalStar.Rootless.CompletionDynamics.distance_limit`, which passes the exact inequality to both limits with no residual factor.
4. `lift_respects` proves independence of the input name before quotient descent. `extend_exact`, `extend_stable`, `extend_unique` and `compatible_iff_extension` handle all packets. The regional result then compares any further input to approximating packets from the cover. `extend_isometry` passes exact packet distances to the completion if the reverse inequality also holds. This alone gives no surjectivity.

Dropping names or the explicit realization map changes the logical problem. The proof chooses no representatives of a sequence of quotient classes. It establishes no general completeness assertion for arbitrary unnamed class sequences, and does not identify this completion with every bounded-energy pinned potential.

## A uniform dynamical check

For a compatible packet endomorphism $s$ with induced extension $T$, `LocalStar.Rootless.CompletionDynamics.run_exact` identifies finite iteration with iteration of the extension on every packet. Writing $R$ for realization and $a_j$ for the packet sampled from $A$, `LocalStar.Rootless.CompletionDynamics.run_uniform_error` proves

$$
D\big(R(s^n a_j),T^n[A]\big)\le\varepsilon_j \qquad \text{for every }j,n.
$$

G564 gives an actual check. For each fixed pair of anchors the native double reflection `omegaHaarCompletion_responseStep` preserves the pairing. Expanding the pairing of the difference proves `LocalStar.Rootless.CompletionDynamics.response_isometry`. Hence `LocalStar.Rootless.CompletionDynamics.response_uniform_error` bounds the error after any number of steps when replacing only the initial state by a finite rational sample. Both evolutions use the same response operator. This check needs no claim that the operator maps packets to packets.

The estimate even permits a precision-dependent step count. It gives no convergence of the orbit as the count diverges and no comparison of **different** regional operators or sampling laws. It does not derive an intrinsic generator, a physical time unit, an outcome rule or a classical limit. Those questions require additional dynamical input.

## Verification scope

Direct imports are `Phase3_0007.SquareSeries`, `Rootless_Global.G591HaarFiniteGradientRealization` and `ConsolidatedR73.HilbertBridges`. The latter translates the native strong and Cauchy conditions to squared-distance inequalities. The draft compiled with Lean 4.35.0 using one thread and local native dependency artifacts. Targeted replay via `leanchecker -v CompletionDynamicsDraft` succeeded. A separate `#print axioms` audit of the 20 public theorems reported only `propext` and `Quot.sound`. This is a draft check, independent of formal candidate acceptance.
