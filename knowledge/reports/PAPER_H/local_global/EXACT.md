# Why no positive integer stride recovers a closed R249 read

[ExactStrideDraft.lean](ExactStrideDraft.lean) · [grid arithmetic](GRID.md) · [two-preparation reduction](STRIDE.md)

For every pin, every actual arity $q=b+2$, every admitted child and the adjacent R249 pair $P,Q$, let $W=(2P-I)(2Q-I)$. In `LocalStar.Rootless.ExactStride.all_positive_strides` the iteration is the actual G565 response iterate. For **each** positive integer $r$ it is impossible to have

$$P W^r x=L_r(Px)\quad\text{for all }x\in H.$$

The rule could depend on $r$ and need not be linear. The statement includes any positive number of doubled steps. It does not concern a restricted ensemble or a varying word.

## The arithmetic gap

Write $\lambda=(q-1)/q^3$, $k=2\lambda-1$ and $z=2k$. The projected difference in the two-preparation experiment at stride $n+1$ is $(1-k^2)C_n(z)v$, where

$$C_0=1,\qquad C_1=z,\qquad C_{j+1}=zC_j-C_{j-1}\ (j\ge1).$$

The native rational recurrence `C` lifts exactly to the real recurrence by `lift_pair`. The bound `quarter` uses $1/q\le1/2$ and $(q-1)/q<1$, giving $0<z+2=4\lambda<1$. The upper endpoint is excluded strictly.

Here is the constructive proof of `no_zero`. For rational $z$, let $t$ be an integer with $0<z+t<1$. Suppose $C_n=0$. Clear the denominators of the finite list $C_0,\ldots,C_n$ with a positive integer $d$ (`clear`). The products $dzC_i$ are integers. At the final index this is zero. At an interior index use $zC_i=C_{i+1}+C_{i-1}$, with the left boundary value $C_{-1}=0$. Therefore $d(z+t)C_i$ are all integers (`shifted`). Since $C_0=1$, the new denominator $d'=d(z+t)$ is itself an integer and $0<d'<d$. Strong induction on the original unary path count excludes such a descent. There is no polynomial root oracle, canonical denominator, trigonometric assumption or numerical tolerance. Substitution of $t=2$ proves `coefficient_nonzero`.

The exact inequality need not give a lower bound uniform in $r$ or $q$. A nearly closed read at finite precision is a separate approximation problem. The [two consecutive reads](RIGIDITY.md) use the intermediate step even when predictions are requested only after a double step.
