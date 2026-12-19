# A fixed root edge changes sign in the limit

[RootLayerDraft.lean](RootLayerDraft.lean) imports [StarPeriodDraft.lean](../selection/StarPeriodDraft.lean), `Phase3_0006.ProfileLimit` and `Phase3_0120.BranchAccess`. The draft namespace is `LocalStar.Rootless.RootLayer`.

Fix an Ω node $a$. Let $e_c$ be the oriented unit edge at $(a,c)$, $D=P_{a,q}$, $E=\sum_{j<q}P_{a\cdot j,r}$ and $W=(2D-I)(2E-I)$. The actual arities are $q=n+2$ and $r=m+2$. The following result holds uniformly in $m$, including the regime $q<r$.

## Exact single-turn estimate

No child cone contains its parent. Thus every summand of $E$ annihilates each root edge, by `p3dr_omitted_edge_unit` and `r227_cut_parent_in_cone`. Theorems `family_root` and `star_root` verify this for the actual finite sum. For any input with $Ex=0$, `error_vector` gives

$$
Wx-(-x)=2(x-Dx).
$$

For $c<q$, `root_residual` derives the parent residual from `r183RootProjectorEntry` and self-adjoint idempotence. This rederives the root identity of `p3sh_root_edge_residual` using its lower-level ingredients. Theorems `root_exact` and `root_bound` yield

$$
\|We_c+e_c\|^2=4\bigl[1-(1-1/q)^2\bigr]=4(2/q-1/q^2)\le 8/q.
$$

The threshold in `root_modulus` is the maximum of $c$ and the native Archimedean bound for $1/\varepsilon_{k+3}$. For every $n$ at or above this threshold, the **squared** error is at most $\varepsilon_k$, by `p3f_arity_inverse_small` and three dyadic doublings. Theorem `root_limit` quantifies this for each fixed label. Theorems `rebase_unit`, `rebase_distance` and `root_rebased` transport the estimate to any common pin without changing the root of the operation.

## Moving labels rule out a uniform estimate

For $c\ge q$, both projections annihilate $e_c$. Their two reflections fix $e_c$ in composition by `omitted_fixed`. Choosing $c=q$ at each stage gives a unit vector and squared error exactly four in `moving_error`. Theorem `no_uniform_root` rules out a simultaneous squared error at most one for every root label at any finite stage. In particular, operator-norm convergence to an operator negating all root edges is impossible. The estimate for fixed labels concerns one turn. Repeated turns and a strong limit on arbitrary completed vectors require separate arguments.

All 14 theorems compiled with Lean 4.35.0. Separate axiom queries reported only `propext` and `Quot.sound`.
