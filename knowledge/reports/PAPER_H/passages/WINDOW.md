# What a local average leaves unresolved

[Native statements](WindowEnergyDraft.lean) · [Two-star spectrum](../transport/JOINT.md) · [Fast-period estimate](../transport/FILTER.md)

## Finite reads on the same edge

Let $L$ be a list of sample indices, with repetitions allowed. Let $w_i$ be nonnegative and sum to one over the list. Write $M x=\sum_{i\in L}w_i x_i$, $P x=M(x^2)$ and $Vx=M((x-Mx)^2)$. In the edge experiment $x_i$ is the signed coordinate and $P x$ is the mean of the local squared coordinates. These quantities describe a deterministic record. No detector model, distribution of initial states or transition probabilities are used.

In `LocalStar.Rootless.WindowEnergy` the native results `split`, `least_squares` and `unique_fit` give

$$
P x=Vx+(Mx)^2,\qquad M((x-c)^2)=Vx+(Mx-c)^2.
$$

Thus the mean is the unique constant attaining the minimum squared error **once the list, weights and loss have been specified**. With strictly positive weights, `flat_iff` says $Vx=0$ exactly when every entry equals the mean. The result `nested` applies two levels of normalized weights. For block means $m_i=M_i x_i$ and within-block residuals $v_i=V_i x_i$, the full mean square is

$$
M^{\rm outer}(i\mapsto P_i x_i)=M^{\rm outer}v+V^{\rm outer}m+(M^{\rm outer}m)^2 .
$$

Discarding the first term at the fine-to-coarse transition loses mean square whenever this term is positive. Different choices of windows or weights can give different splits.

For the actual upper double turn $F$ at $p$ and lower double turn $G$ at the selected child on the same completion, prepare the root edge unit $X$. Since $GX=X$ and $G$ preserves pairings, the sequences $\langle X,(GF)^n X\rangle$ and $\langle X,(FG)^n X\rangle$ agree for every $n$ by `same_trace`. For a strict increase of the upper arity the first cycle differs from the initial read by `changed`. Consequently **any** strictly positive normalized list containing indices zero and one has equal nonzero residuals in both orders by `paired_residual`. The finite statement gives no uniform lower bound as the arities grow. A scalar variance cannot distinguish the two orders even with perfect data on this preparation.

## Limit with changing windows

The native `scaled_limit` treats uniformly weighted normalized finite lists, varying with $n$. Suppose a signed array is

$$
a_{ni}=f_n x_{ni}+d_{ni}+z_n ,
$$

where $z_n$ is constant within each window. If $f_n\to f$, $M_n x_n\to0$, $P_n x_n\to b$ and $P_n d_n\to0$, then

$$
V_n a_n\to f^2 b .
$$

There is no convergence requirement on $z_n$. The proof uses `translate` to remove it exactly. The mixed term vanishes by `uniform_cross`, a finite Cauchy–Schwarz bound. No independence or decorrelation is assumed. The specialization `eighth` takes $f=b=1/2$ and gives $(1/2)^3=1/8$.

**Analytical application.** For the prescribed alternating double turns with widths $q,q+1,q+2$, take the signed return formula in JOINT. Set $f_q=A\eta$, $x_{qj}=\cos((n+j)\theta_+)$, and freeze the slow part and offset at their starting value $z_q=1-A+A(1-\eta)\cos(n\theta_-)$. The remaining slow change is $d_{qj}$. Take $N$ consecutive samples with $N$ nearest to $2\pi/\theta_+$. For $k=1,2$ and large $q$ the finite geometric sum gives

$$
\left|M_q e^{ik(n+j)\theta_+}\right| =
\frac{|\sin(kN\theta_+/2)|}{N|\sin(k\theta_+/2)|}=O(q^{-1}),
$$

since $|N\theta_+-2\pi|\le\theta_+/2$. Thus the fast mean tends to zero and the fast second moment to $1/2$. Also $|d_{qj}|\le N\theta_-=O(q^{-1/2})$, and $A\eta\to1/2$. The variance limit is $1/8$ for arbitrary starting indices. The trigonometric formula, the arity asymptotics and their identification with the native reads are analytical inputs to this application. The Lean implication alone selects neither a window nor an execution law.
