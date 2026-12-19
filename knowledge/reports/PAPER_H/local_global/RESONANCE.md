# Positive factorization at a resonant sampling interval

[StarResonanceDraft.lean](StarResonanceDraft.lean) imports [StarStrideDraft.lean](StarStrideDraft.lean) and [CrossingSpanDraft.lean](CrossingSpanDraft.lean). All declarations in this note have prefix `LocalStar.Rootless.StarResonance` unless another namespace is given. Use the same node, actual arities $q<m$, parent projection $D$, full admitted child projection $E$ and $W=(2D-I)(2E-I)$ as in [STARSTRIDE.md](STARSTRIDE.md). The coefficient is $\mu=(m-q)/(q(m-1))$.

## Two readings at arbitrary arity

For every input on the completed energy space the parent readings $Y_j=DW^j x$ satisfy

$$
Y_{j+2}=2DW Y_{j+1}-Y_j.
$$

This is a vector equality. The proof of `read_recurrence` adapts `LocalStar.Rootless.RegionalRigidity.read_recurrence` to the finite sum of child projections. Theorems `child_self` and `child_orthogonal` derive the required reflection identities from the actual star. Thus the ordered pair of consecutive readings evolves by a fixed rule without a resonance assumption. An initial pair is extra information when the first reading alone does not determine the second one.

## Why a single reading suffices every third turn when $4\mu=1$

Assume $Dx=0$. The key input is `LocalStar.Rootless.StarCompression.crossing_span`, which places $DEx$ in the span of the visible contrasts for **every** hidden input. Then $Y_1=2DEx$ lies there as well. On this span $DEz=\mu z$ and $Dz=z$, hence $2DWz=2(2\mu-1)z=-z$. Theorems `quarter` and `active` prove this action, including scalar multiples of visible vectors. Consequently

$$
Y_0=0,\qquad Y_2=-Y_1,\qquad Y_3=0.
$$

This proves `hidden_triple`. Applying it to $x-Dx$ and using `turn_difference` gives `factor`,

$$
DW^3 x=DW^3(Dx).
$$

Theorems `triple_factor` and `triples` iterate the result. For every $n\ge0$, $L_n(y)=DW^{3n}y$ satisfies $DW^{3n}x=L_n(Dx)$ on the whole carrier. This sufficiency proof uses the entire hidden subspace. The vanishing response of one contrast after three turns would not by itself establish the result.

## Arity interpretation and limits

In ordinary integer arithmetic, $4\mu=1$ is equivalent to $(4-q)m=3q$. For $2\le q<m$, positivity forces $q<4$. Substitution gives exactly $(q,m)=(2,3)$ and $(3,9)$. The companion module [StarSamplingDraft.lean](StarSamplingDraft.lean) formalizes this enumeration in `LocalStar.Rootless.StarSampling.arity_iff`. The Lean hypothesis in this module is the scalar equality. Its arity parameters are indices two below the actual arities.

The factorization concerns the selected parent and the specified finite star. It does not assert that the third power is the identity, that the evolution closes after one turn, or that different regions adopt the same sampling rate. In particular it supplies no intrinsic rule choosing which observations to perform.

The module compiled with Lean using one thread and passed `leanchecker --verbose StarResonanceDraft` replay. A separate axiom audit of all eleven public theorems returned only `Quot.sound` and, for ten of them, `propext`.
