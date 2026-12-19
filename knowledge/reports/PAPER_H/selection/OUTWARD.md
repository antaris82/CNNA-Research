# A fixed region eventually sees no change from an outward star

[OutwardStarDraft.lean](OutwardStarDraft.lean) imports [JoinedStarDraft.lean](JoinedStarDraft.lean), [ProjectiveDynamicsDraft.lean](../local_global/ProjectiveDynamicsDraft.lean) and [StarPeriodDraft.lean](StarPeriodDraft.lean). Draft identifiers below have the prefix `LocalStar.Rootless.OutwardStar.`

Let $A_n$ be the native anchor `p3dotOut n` at spine position $-n$, with arity $n+2$. Write $P_a$ for sector reminimization at anchor $a$. The operator `out` at $n,m$ is a single star turn at the root of $A_n$ with child arity $m+2$, conjugated by the native rebase to and from that root. The common pin $p$ is arbitrary.

## A geometric identity

The child of $A_{r+1}$ with label zero has the root of $A_r$, since $-(r+1)+1=-r$. For $k<n\le m$, `spine_step` and `first_contains` put $A_k$ inside both $A_n$ and the label-zero child sector of arity $m+2$. The proof uses `p3dot_out_monotone` up to $n-1$, followed by enlargement at that same root. The strict inequality leaves a step on the spine. No claim is made for $k=n$.

Thus both reflections fix $P_{A_k}x$ by `JoinedStar.child_fix` and `JoinedStar.turn_fixed`. Theorem `out_pair` follows from `StarPeriod.turn_pair` and the rebase pairing. If $U_{n,m}$ denotes `out`, the conclusions `out_fixed` and `out_read` are

$$
U_{n,m}P_{A_k}=P_{A_k},\qquad P_{A_k}U_{n,m}=P_{A_k}.
$$

The second identity follows by testing against every vector in the earlier sector and using preservation of the pairing. It applies even to inputs with components outside that sector.

## Quantifiers

By `p3dot_out_cofinal`, for every **fixed** anchor $a$ there is $k$ such that both identities hold with $P_a$ for every $n>k$, every $m\ge n$ and every input. Theorem `eventual_region` derives these equalities by nested projection. The threshold may depend on $a$. Changing the observed anchor along with the turn is a different experiment. These fixed-region identities alone do not claim convergence in operator norm or selection of a physical clock.

All six theorems compiled with Lean 4.35.0. Separate axiom queries returned no axioms for the two geometric lemmas and only `propext` and `Quot.sound` for the other four.
