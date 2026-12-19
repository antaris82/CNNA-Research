# From finite order to a strong constraint on physical time

[GridTailDraft.lean](GridTailDraft.lean) · [One site](ROWBUDGET.md) · [Permutation proof](SWAPS.md) · [Sign operators](../reactivation/WORDLIMIT.md)

## A sign estimate independent of how many sites act

Take [the finite product order](GRID.md) with one turn per selected site and layer. A layer has parent and child widths $p_i,m_i$ with $q\le p_i<m_i\le p_{i+1}$. The finite support is arbitrary. Fix a pin and an edge $e=e_{a,c}$. Once $q$ exceeds the labels of $a$ and $c$, the finite output $U$ satisfies
$$
\|Ue-\sigma_a e\|
\le 2\sqrt{1-(1-1/q)^2}+\sqrt{8/q+16/(q-1)},
\qquad \sigma_a=(-1)^{\#\{\text{turns at }a\}} .
$$

Indeed, by confluence put the selected strict ancestors of $a$ first, then all selected turns at $a$ in increasing width, then all remaining turns. Each group can be empty. Every preceding turn fixes $P(a,q)e$ by [OtherRoot.common_fixed](../reactivation/OTHER.md), so the entire first group changes $e$ by at most twice its residual norm. The middle group is an isometry and obeys [the one-site bound](ROW.md). Every following turn fixes $e$ and its negative exactly. The triangle inequality gives the estimate.

## Native scope

The Lean proof uses dyadic squared-distance bounds. The index of width $q$ is $q-2$. The head of a list acts last.

* `ancestor` and `shared` establish the common fixed comparison vector, `before_site` bounds the whole preceding list and `suffix` fixes the signed probe. The block estimate `block` permits an arbitrary middle action satisfying its distance hypothesis.
* `Layers` requires the next lower index to be at least the preceding upper one, at the same site. The initial lower index may exceed the common lower bound. The predicate also allows zero-width increments. `transport` realizes each such list as a `RowBudget.History` on the site's own pin. `threshold_bound` then proves the estimate to any requested precision without a length condition.
* `SortedAt` asks for a decomposition **with the same operator** at the nominated site, with an ancestor list, a local list of the designated parity and a following list outside the ancestor set. `Family` requires such a decomposition eventually for every prescribed lower index and each fixed probe site. `comparison` lifts to every fixed input by density. The theorem `rigidity` proves that every attained strong limit squares to the identity. The theorem `divisible` rules out any nonidentity family of these limits in which each map is a square of another member.

The native theorem takes the decomposition as input. For finite grids it follows by listing first the strict ancestors, then the site, then all other sites. Within each set use increasing layer order with ancestors first on ties. [ScheduleSwap.grid_equal](ScheduleSwapDraft.lean) proves equality of two valid orderings for successor layers. Construction of this particular sorted list from an arbitrary input and the extension to general arity jumps are analytical here. The proof does not assume a chronological discovery of all ancestors on the rootless tree.

## Even the carried history has constrained local readings

For a fixed unit edge $e$, any unit state $x$ and its output, pairing preservation gives
$$
|\langle Ux,\sigma_a e\rangle-\langle x,e\rangle|
=|\langle Ux,\sigma_a e-Ue\rangle|
\le\|\sigma_a e-Ue\|.
$$
`moving_read` is the native squared inequality. It is uniform over the moving preparation, although the strong comparison of full vectors is only pointwise. This difference is essential.

Consider one continuing history whose every late interval between completed layer boundaries has the indicated product order, with all lower widths in those intervals tending uniformly to infinity. The following consequences use ordinary real limits. Starting with any unit state, let $a_n$ denote a fixed edge amplitude at boundary $n$ and $S_n$ the cumulative parity sign of visits at its source. For every $m\ge n$, the difference $|S_m a_m-S_n a_n|$ is bounded by the preceding estimate at the minimum width of the tail. Hence $S_n a_n$ is Cauchy. The edge energy converges even when the signed read keeps reversing. This implies convergence for any **fixed finite** collection of edge energies. There is no interchange with a sum over all edges.

Let $b$ be the limiting corrected amplitude on that edge. For any windows entirely in the tail with nonnegative normalized weights, write $M$ for the weighted mean and $h=M S$. Uniformly over these windows,
$$
M(a^2)=b^2+o(1),\qquad (Ma)^2=b^2 h^2+o(1),\qquad
V(a)=b^2(1-h^2)+o(1).
$$
Indeed $a_j=b S_j+o(1)$ uniformly there and all amplitudes have modulus at most one. Apply [the finite variance identity](WINDOW.md). Sampling one parity retains the signed level up to a common sign. Giving both parities equal weight transfers the entire limiting mean square into variance. A persistent local variance therefore does not even require persistent transfer of squared energy between edges. Neither a detector click nor a physical duration follows from that variance.
