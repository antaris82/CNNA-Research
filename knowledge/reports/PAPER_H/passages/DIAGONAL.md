# What arbitrary repetition can change in an ordered refinement

The following analytical bound holds on the real Hilbert realization of the named completion. It does not impose a time parameter, a cutoff on the number of sites or an upper bound on the number of turns.

Start with [the finite site and layer order](GRID.md). At each site and layer replace the one turn by **any finite nonnegative power** of that turn. The power is one block. Do not interleave letters from two comparable blocks. All arities are at least $q$. The finite support, integer powers, number of layers and even the arity intervals can change with $q$. Write $U_q$ for the resulting operator on the fixed carrier. The assumed order still allows regrouping by site because the relevant pairs commute before taking powers.

## Compression to a fixed edge

Let $e=e_{a,c}$ and $f=e_{b,d}$ be fixed oriented edge units. In site order put the strict ancestors of $b$ first, then $b$, then the other sites. This is a linear extension since the ancestors including $b$ form a lower set. Write the product as $U_q=R V L$ with $L$ applied first. By [OtherRoot.outside_fixed](../reactivation/OtherRootDraft.lean), $Rf=f$. The block $V$ consists of all turns at $b$ and can be empty. Thus
$$
\langle f,U_q e\rangle=\langle f,V L e\rangle .
$$

Suppose first that $b$ is an ancestor of $a$, allowing equality. Every site of $L$ is then a strict ancestor of $a$. For $q$ exceeding the finitely many labels of $a$ and $c$, all these sites fix $y=P(a,q)e$. Indeed [reach and common_fixed](../reactivation/OTHER.md) apply at their own lower widths by nestedness. The threshold is independent of the number and heights of the ancestors. The [root residual](../reactivation/ROOT.md) gives
$$
\|L e-e\|\le 2\|e-y\|=2\sqrt{1-(1-1/q)^2}=:\delta_q .
$$
If $a\ne b$, $V$ also fixes $y$. This bounds the off-diagonal entry by $\delta_q$. For $a=b$ it yields
$$
\left|\langle f,U_q e\rangle-\langle f,V e\rangle\right|\le\delta_q .
$$
In particular, the diagonal is governed to this accuracy by the returns of the one site, even when the word visits unboundedly many other sites.

## Symmetry that actually remains

For $a=b$ and $d\ne c$, permute the first $q$ child subtrees at $b$ fixing $c$. The root-edge input $e$ and every turn in $V$ are invariant under these permutations, the latter by conjugation. Thus the $q-1$ other admitted outgoing entries of $Ve$ agree. Their squares sum to at most one. For $q>\max(c,d)$ this gives
$$
|\langle f,U_q e\rangle|\le\delta_q+1/\sqrt{q-1}.
$$

If $b$ is not an ancestor of $a$, all permutations of the first $q$ child subtrees at $b$ fix $e$. They commute with $V$ and every letter of $L$. Thus the $q$ admitted outgoing entries of $V L e$ agree and the bound is $1/\sqrt q$. No symmetry of $R$ is needed.

Here is the basis for both symmetry arguments. A permutation at $b$ acts isometrically by permuting the edge units and extends by [density](../reactivation/LIFT.md). On a projection rooted at an ancestor of $b$, an arity at least $q$ admits either the same permuted first $q$ labels at $b$, or no path to $b$. It preserves every defining balance equation, including the zero sum at the root, and the equal splitting of the Haar tails. The inverse permutation has the same property. The projected sector is therefore invariant in both directions. Each child projection of a strict ancestor is rooted at or above $b$ or on a separate branch. At $b$ itself the child projections of its turn can be permuted but their sum is invariant. This proves the claimed commutation for the restricted prefix, using the [sector description](../transport/FINITE.md). It does not assume global invariance of the execution under arbitrary relabeling as in [RELABEL](../transport/RELABEL.md).

## Consequences for time and for local loss

* All fixed off-diagonal entries go to zero uniformly in the allowed schedules. Any weak operator limit is a real diagonal contraction. Conversely convergence of all the diagonal entries gives weak convergence by density and the common norm bound.
* A strong limit is an isometry, hence diagonal with entries in $\{-1,1\}$. Every such limit squares to the identity. Conversely if all diagonal entries tend to signs, the squared distance to the corresponding signed unit tends to zero on every edge, which suffices by density.
* For any family of strong limits satisfying $T_t=T_{t/2}^2$, every $T_t$ is identity. Even an onto isometric weak limit would already imply strong convergence. A real diagonal contraction may describe loss from finite probes. A group of such contractions with inverse times would again be isometric.
* For one turn per selected site and layer, [ROW](ROW.md) gives the actual signs directly, with no assumption that a strong limit exists. For the critical repeats in [REPEATS](REPEATS.md), weak attenuation is possible. A diagonal entry of modulus below one implies that a positive fraction of the energy of that input escapes every fixed finite list of edges containing it. The total norm stays one.

The two neighboring stars in [JOINT](../transport/JOINT.md) are revisited after completing the other block, violating the ordered single passage. [MIX](../transport/MIX.md) also returns to smaller arities. These experiments therefore escape the theorem. The result puts a necessary condition on a proposed nontrivial strongly continuous flow on the fixed real carrier. It does not exclude moving comparisons, different local rules, nonlinear feedback, or a changing preparation. The symmetry proof and arbitrary-power conclusion are analytical.
