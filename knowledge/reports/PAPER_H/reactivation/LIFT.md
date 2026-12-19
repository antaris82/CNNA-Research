# From edge tests to the completed Ω space

[EdgeLiftDraft.lean](EdgeLiftDraft.lean) works in `LocalStar.Rootless.EdgeLift`. Fix the reference node $p$ and its real named energy completion $H$. Write $D(x,y)=E(x-y)$ for `r73HaarSqDist` and $e^*$ for the native vector `r163EdgeUnit p e`. The bound below concerns squared distance.

## Which quantifiers survive completion?

Let $i$ range over an arbitrary type and $A_n(i)$ describe the admitted indices at threshold $n$. Higher thresholds may only remove indices. For each $i$, both maps $U_i,V_i:H\to H$ preserve the native pairing. Assume for each edge $e$ and precision $k$ that

$$
\exists n\ \forall i,\quad A_n(i)\Longrightarrow D(U_i e^*, V_i e^*)\le 2^{-k}.
$$

Then `from_edges` proves

$$
\forall x\in H\ \forall k\ \exists n\ \forall i,\quad A_n(i)\Longrightarrow D(U_i x,V_i x)\le 2^{-k}.
$$

The threshold may depend on $x$ and $k$. It works simultaneously for every admitted index, including any choices encoded in $i$. For a substantive asymptotic interpretation the application must also establish that admissible indices remain available. No nonemptiness is needed for the implication itself.

## Native proof

1. `maps_zero`, `maps_add`, `maps_scale` and `isometry` derive linearity and exact distance preservation from pairing preservation. For example, the additivity defect pairs to zero with every image vector, hence also with itself. No surjectivity is used.
2. `scaled` bounds the square of each real coefficient by a native integer and adjusts precision using `omegaCylinderTraceModulus_bound`. `summed` takes the larger of two thresholds at precision $k+2$. The squared distance of a sum costs at most twice each squared error. `finite_sum` covers every finite list with arbitrary real coefficients.
3. `packet_expansion` identifies each finite rational gradient packet with its actual edge projection. G591 supplies the drops and G593 proves projection fixes all vectors supported on the cut. Thus `packet` applies to the realizations of [CompletionDynamicsDraft.lean](../local_global/CompletionDynamicsDraft.lean).
4. `approx_transfer` uses nonexpansion and two squared triangle estimates. If a center $y$ approximates $x$ at precision $k+4$ and both outputs at $y$ agree to that precision, then their squared distance at $x$ is at most $2^{-k}$. The theorem `from_packets` uses `CompletionDynamics.sample_error` with that precision and quotient induction. This last step works even for nonexpansive maps that need not preserve pairings.

The other direct native imports are `Phase3_0010.PresentedClosure` and `Rootless_Global.G593HaarFiniteEdgeProjection`. The estimates use `p3h_sqdist_add_bound`, `p3h_sqdist_scale` and `p3j_sqdist_triangle_bound`.

## Moving preparations

`finite_family` gives one threshold for any finite list. More generally, `covered_family` gives one threshold for **all** $x\in C_i$ at every admitted $i$, provided that for each precision the sets $C_i$ eventually share one finite list of approximating centers in $H$. This includes a fixed totally bounded family. The corollary `moving_input` covers preparations tending to one fixed vector along the admitted indices.

An analytical check explains the restriction. On a sequence of distinct edge units, take the identity and the sign reversal of just the current unit, fixing its orthogonal complement. Each fixed edge sees eventual equality. The moving unit itself always gives squared distance four. Thus fixed-input convergence alone does not give a single bound on the entire unit ball. This example illustrates the quantifiers independently of any proposed native execution schedule.

The isolated module compiled under Lean 4.35.0 using one worker and passed `leanchecker -v EdgeLiftDraft`. The earlier completion module was rebuilt from its unchanged source. This local result neither supplies the edge hypothesis for a particular schedule nor selects an execution law.
