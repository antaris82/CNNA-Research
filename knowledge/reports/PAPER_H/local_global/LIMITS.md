# What survives the passage to a larger view?

This is the analytical part of CL-218. The formal boundaries are given in [overlaps](OVERLAP.md), [compression](STAR.md), [crossing range](SPAN.md) and [coordinate spectrum](SPECTRUM.md). Statements about the ordinary real or complex Hilbert realization in this note are arguments to review. None constitutes a proof of a physical limit.

## One carrier and several operations

An [Ω vertex](../../../../GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean) has countably many children. [G0m](../../../../GlobalOmega/FiniteSlices/Rootless_Global/G0mFiniteSliceBoundary.lean) keeps an omitted child attached to its actual parent. Even on this tree, a chosen cut has an exterior. Ends and a final leaf are different concepts. Lack of a last vertex does not imply an infinite number of interactions or preclude a stable record.

A finite list of construction steps, finite arity at unlimited depth, and a finite-support rational gradient are distinct. At fixed arity, lifting one more word symbol and re-minimizing an observable on a larger energy sector have different domains. See [the three inclusions](../order/REFINEMENT.md). The named energy completion identifies representatives by approximation in energy. A fixed nonexpansive evolution survives approximation of its input with a uniform bound in the number of steps. Replacing the evolution at every refinement changes the problem.

A concrete loss of information occurs already at one vertex. Use the [R249 edge profile](../order/CLOCK.md) for a fixed admitted label $c$. The root drops of the unit mode $w_p$ are $-(p-1)/p$ on $c$, $1/p$ at the other $p-1$ admitted labels and zero elsewhere. They sum to zero. Propagating the incoming drop equally at each next admitted vertex preserves local balance. In the edge Hilbert realization, for the negatively oriented unit edge $e$,

$$\|w_p-e\|^2=2-2(p-1)/p=2/p.$$

The other root drops have sum $(p-1)/p$ but squared norm $(p-1)/p^2$. The limiting single edge violates balance at both endpoints. Thus the unweighted sum on the whole countable star has no continuous extension from finite sequences in the energy norm. The energy limit alone cannot carry every discrete predicate. Compare [G234](../../../../GlobalOmega/FreeResponse/Rootless_Global/G234BalancedCurrentApproximation.lean). This is a static effect.

## The finite star and the compound word

At a parent, its chosen child and that child's admitted children, fix arities $p<q<m$. Write $P,D,F_i$ for the projections, $E=\sum_{i<q}F_i$ and $R_A=2A-I$. Keep the following word fixed for the duration of a run,

$$V=(R_D R_E)^2(R_P R_D)^2.$$

This is a different experiment from the [single-star classification](SAMPLING.md). Use $\rho=(p-1)/p$, $\lambda=(p-1)(q-p)/(p^2(q-1))$ and $\mu=(m-q)/(q(m-1))$. For the incoming unit mode $w$ set $r=Dw/\sqrt\lambda$, $x=(w-Dw)/\sqrt{1-\lambda}$. Let $W$ denote the span of the $q$ visible child contrasts and $Tz=(\mu z-Ez)/\sqrt{\mu(1-\mu)}$ on it. If $B$ is the normalized projection of $r$ onto $W$, the proposed frames are $(r,x)$ and $(B,TB)$.

The [two cross terms](OVERLAP.md) yield the missing cancellation. Put $s_i=\langle w,w_i\rangle$, $f_i=\langle w,F_iw_i\rangle$ and $\lambda'=(q-1)\mu/q$. Then $f_i-\lambda's_i$ is constant over the admitted labels, including the new ones. Since $F_iw_j=g_{ij}F_iw_i$ and the simplex Gram columns sum to zero, $\langle x,Ew_j\rangle=0$. Hence $x\perp TW$. The cross matrix is $\operatorname{diag}(\sqrt\rho,0)$. For the first pair, [the one-line crossing argument](../../../../PHASE_III/Phase3_0201/FoilR249CrossingRange.lean) and its adjoint confine the noncommuting part to the plane of $w,Dw$. For the second, the crossing range is exactly $W$ with its partner $TW$. On the respective orthogonal complements the projections commute and the squared reflection pairs act as identity. This explains the reduction to four coupled coordinates. A native theorem intertwining the compound word with all four columns is still required.

With $a=8\lambda(1-\lambda)$, $b=8\mu(1-\mu)$, and $\xi_j=1-\cos\phi_j$, the [coordinate polynomial](SPECTRUM.md) gives, conditional on that identification,

$$S=\xi_f+\xi_s=a+b-ab\rho/2,\qquad P_*=\xi_f\xi_s=ab/p.$$

Since $\lambda,\mu\le1/p$, $P_*/S^2=O(1/p)$, the large root is $S(1+O(1/p))$ and the small one is $(P_*/S)(1+O(1/p))$. Expanding $1-\cos\phi$ at zero gives the leading estimates

$$\phi_f\sim4\sqrt{\lambda+\mu},\qquad
\phi_s\sim4\sqrt{\lambda\mu/(p(\lambda+\mu))}.$$

For $q=p+1$, $m=p+2$ the ratio is asymptotic to $2\sqrt p$. Other choices change the coefficient. For a real orthogonal two-plane decomposition the fast weight of $w$ is $(d-\xi_s)/(\xi_f-\xi_s)$ with the first loss $d$ from the spectrum note. The slow weight is its complement. At fixed round number the word tends to identity under this decomposition, since each squared pair has norm displacement bounded respectively by $4\sqrt\lambda$ and $4\sqrt\mu$. A growing count of rounds is an additional scaling choice. Replacing $w$ by $e$ changes any return amplitude by at most $2\sqrt{2/p}$ by isometry, even for growing counts.

## Full cones and the order of limits

In the edge realization the proposed fixed-root strong limit of $P_{u,p}$ is the diagonal projection $C_u$ onto the descendant edges below $u$, excluding the entering edge. [G556](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G556HaarCompletionProjectionGeometry.lean) localizes the outputs. Any fixed interior edge has finite address. Its local unit mode eventually lies in the enlarged sector by nesting and approximates the edge as above. Orthogonal best approximation, finite linear combinations and contractivity give the strong limit. Omitted labels keep the norm error at one. All $C_u$ commute. Taking this limit before forming relative clocks may erase the very noncommutativity used by those clocks.

For the unital operator-norm algebra generated by all finite-arity sector projections, the proposed distance of $C_u$ to the algebra is $1/2$. For each finite polynomial choose a label larger than every arity used and take the corresponding edges at $u$ and at its parent. All its projection generators annihilate both by the [omitted-edge test](../../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/InvariantState/OmegaEscapingEdges.lean). The polynomial acts by its constant $c$ on both. The cone distinguishes them, hence the norm error is at least $\max(|c|,|1-c|)\ge1/2$. Pass to norm closure. The approximant $I/2$ attains the bound. This comparison uses the specified Hilbert space and algebra.

## Two further limits

An observed trace with unresolved intermediate changes is consistent with the arithmetic and with a continuous global orbit. Its incompleteness does not prove a missing interval of physical time. The logical cost of deciding eventual silence is tested [separately](LOGIC.md). A semiclassical comparison still needs an observable map, a family of states, a controlled parameter and bounds on the evolution of those observables. A classical continuum then requires a limiting state space, trajectories and compatible scales across regions. Neither passage is supplied by energy completion. The [oscillator comparison](../OSCILLATOR.md) and [spacetime requirements](../POINCARE.md) remain in force.
