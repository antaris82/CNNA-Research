# Can an unmarked global time respect every local relabeling?

**Conditional analytical obstruction.** This test keeps the directed parent relation and removes the ordering of child labels. Imposing this invariance is an additional physical or structural hypothesis. Native words carry labels and finite initial segments, so the test cannot be imposed on them without an argument.

On the ordinary real Hilbert realization of the named Ω energy completion, let $G$ contain every permutation of finitely many child subtrees at any one vertex, leaving subsequent labels in each moved subtree unchanged. Act on edge units by $U_\pi e=\pi(e)$. The edge units are orthonormal, their finite linear combinations are dense by [finite-edge approximation](../reactivation/LIFT.md), and the action extends isometrically by completion. This uses the countably infinite child set of the ambient Ω, even when individual views are finite.

Suppose a bounded linear operator $T$ commutes with every $U_\pi$. For distinct edges $e,f$ one has

$$
\langle Te,f\rangle=\langle T\pi(e),\pi(f)\rangle.
$$

* If $f$ is not an ancestor of $e$, the permutations fixing $e$ can move $f$ to infinitely many distinct edges. For a descendant, permute the children at the source of $f$. In disjoint branches the same operation works, including the case of two siblings where the permutations must fix the label of $e$. All these coordinates of $Te$ agree. The finite Bessel bound forces the common value to vanish.
* If $f$ is a strict ancestor of $e$, permute the children at the source of $e$ while fixing $f$. For any $n$ obtain distinct units $e_i$ with the same pairing $b=\langle Te_i,f\rangle$. Now $n|b|\le\|T\|\sqrt n$ by applying $T$ to their sum, so $b=0$. No adjoint is needed.

Hence $Te=\lambda_e e$ on every oriented edge. A real isometry has $\lambda_e^2=1$ and therefore $T^2=I$. Any divisible family of such isometries must be trivial because each member is the square of another. Even without divisibility every such isometry keeps the squared edge contributions fixed. The same argument for bounded complex linear operators yields diagonal scalars, allowing complex phases while still excluding transfer of squared edge weights.

The [controlled synthesis](MIX.md) distinguishes particular labels and therefore evades the hypothesis. So could a rule depending covariantly on a marked preparation, e.g. $T_{\pi x}=U_\pi T_x U_\pi^{-1}$. A nonlinear selection law, a moving identification of edge spaces or a construction that retains the order of the labels requires its own test.
