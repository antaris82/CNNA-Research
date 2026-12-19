# Paper G · Signed responses, causal action and refinement

**Status.** Analytical comparison at CNNA commit `8932a488320890b89753a7478fa28312c078131e`. The finite matrix deductions below are pencil-and-paper results. No Lean certificate or numerical sweep is claimed here. The question is whether the native angle and the measure determine a spectral causal relation, and whether such an assignment could survive refinement.

## 1. What the angle fixes

Paths below are relative to the repository root at the pinned commit.

* `PHASE_II/RESEARCH_R248_GENERAL_ARITY/R248_ProfileTruncation.lean` (`r248Arity`) and `PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean` (`r249P`, `r249M`) give arity $p=b+2$ and numerator $p-1$.
* `PHASE_III/Phase3_0101/AnglePersistence.lean` (`p3cy_adjacent_angle_mode`, `p3cy_adjacent_angle_unit`, `p3cy_adjacent_angle_strict`, `p3cy_adjacent_lambda_exact`) and `PHASE_III/Phase3_0200/FoilNativeFlow.lean` (`ff_foil_adjacent_native_lambda`, `ff_foil_adjacent_actual_iterate`) identify the adjacent mode and its discrete response.
* Under `Interfaces/LocalGlobalBridge/Rootless_Global/`, see `G552HaarCompletionProjectionLaws.lean` (`omegaHaarCompletion_reminimize_idem`), `G555HaarCompletionExactOrthogonality.lean` (`omegaHaarCompletion_reminimize_selfAdjoint`) and `G570HaarAngleEigenplane.lean` (`OmegaHaarAngleMode`, `omegaHaarAngleMode_product`).

In ordinary Hilbert notation the unit mode $u$ satisfies $Pu=u$ and $PQu=\lambda u$ with $\lambda=(p-1)/p^3\in(0,1/8]$. The upper bound follows from monotonic decrease for $p\ge2$. The vector $Qu$ has squared norm $\lambda$ and inner product $\lambda$ with $u$. Thus $u,Qu$ span an invariant plane, with $P,Q$ of rank one **on this plane** and $\operatorname{tr}(PQ)=\lambda$. This argument assigns no global rank to either cut.

## 2. External model and normalization

[Finster, *Causal Fermion Systems: Discrete Space-Times, Causation and Finite Propagation Speed*](https://arxiv.org/pdf/1812.00238), Def. 1.1 and §2, Eqs. (2.1)–(2.5), Def. 2.1, gives the ambient complex Hilbert space, operators of bounded positive and negative inertia, positive measure, action and constraints. At spin dimension one there may be **at most** one eigenvalue of each sign. The variational problem fixes total mass and integrated trace and imposes a bound $T\le C$ on the integrated squared spectral weight.

[Finster, Jonsson and Kilbertus, *Numerical Analysis of the Causal Action Principle in Low Dimensions*](https://arxiv.org/pdf/2201.06382), §2, pp. 4–5, Eqs. (2.1)–(2.8), varies support points and nonnegative masses with an upper bound on the number of atoms. It uses local trace one, total mass one and omits the boundedness constraint in that problem. Fixing both cut lines restricts the competitors further.

For comparison use the complexified plane and the two-dimensional parametrization in that paper, §3, Eq. (3.2) and Lemma 3.1, Eqs. (3.4)–(3.6). Set

$$
X=\tfrac12(I+\tau(2P-I)),\qquad
Y=\tfrac12(I+\sigma(2Q-I)),\qquad \tau,\sigma\ge1.
$$

These trace-one operators are **additional assignments**. The signed eigenvalues of $X$ are $(1+\tau)/2,(1-\tau)/2$. Equivalently, writing $r_-=(\tau-1)/(\tau+1)$ gives $X=(P-r_-(I-P))/(1-r_-)$, $0\le r_-<1$. A raw response $2(P-r_-(I-P))$ requires division by its trace $2(1-r_-)$ before comparing actions. Positive rescaling preserves the causal class but generally changes the action. The ratio $r_-$ has no identified relation here to any clock scale.

Write $c=2\lambda-1$ and $z=\tau\sigma$. Taking traces and determinants gives $\operatorname{tr}(XY)=(1+zc)/2$ and $\det(XY)=(\tau^2-1)(\sigma^2-1)/16$. Hence the characteristic discriminant is

$$
D=\operatorname{tr}(XY)^2-4\det(XY)
=\tfrac14(\tau-\sigma)^2+\lambda z[1-(1-\lambda)z].
$$

This is one quarter of the radicand in Eq. (3.4). The eigenvalues $\mu_1,\mu_2$ are real of the same weak sign or a conjugate pair. Consequently $L(X,Y)=(|\mu_1|-|\mu_2|)^2/2=D_+/2$, where $a_+=\max(a,0)$. In particular $L(X,X)=\tau^2/2$.

| Condition | Spectral classification in the two sources above |
| --- | --- |
| $D>0$ | Timelike, unequal moduli |
| $D<0$ | Spacelike, conjugate pair of equal moduli |
| $D=0$ | Repeated real root, hence spacelike by equal moduli, on the degeneracy locus of Eq. (3.10) |

The last row matters. [Finster and Schiefeneder, *On the Support of Minimizers of Causal Variational Principles*](https://arxiv.org/pdf/1012.1589), Defs. 1.2 and 1.4, distinguishes spectral and abstract sign conventions. Def. 1.4 calls a zero of the smooth kernel lightlike and separately defines a boundary by a sign change in every neighborhood. For this positive-part model the kernel is $D/2$. A zero alone does not establish such a sign change in a restricted family. For example $\lambda=0$ with equal radii gives zero throughout that family.

For $\sigma=\tau$ and $0<\lambda<1$ the threshold is $\tau^2=1/(1-\lambda)$. At $p=2$ the values $21/20$ and $6/5$ give respectively $D=49833/10240000$ and $-117/2500$. Both choices have strict mixed signature and allow identical masses. For each fixed $\tau>1$, sufficiently large arity gives $D<0$ since $\lambda\to0$. This compares different arities. It says nothing about the depth evolution of one fixed tree.

## 3. Two fixed lines, independently variable signed eigenvalues

**Proposition.** Suppose $0<\lambda<1/2$. Allow independent $\tau,\sigma\ge1$ and masses $a,b\ge0$ with $a+b=1$ (here $b$ denotes a mass). Then

$$
S=\tfrac12(a^2\tau^2+b^2\sigma^2)+abD_+
\quad\ge\quad S_0=\frac{1+\lambda^2}{4}.
$$

Equality requires and is attained by $a=b=1/2$ and $\tau=\sigma=1$. This covers the common-radius family. The sign freedom is in the operators. Negative masses are inadmissible.

**Proof.** It suffices to study $S\le S_0$. Dropping the cross term gives $1/4+(a-1/2)^2\le S_0$, hence $\min(a,b)\ge(1-\lambda)/2$. Put $\delta=\tau^2+\sigma^2-2$. On $1\le z\le 1/(1-\lambda)$ the concave function $\lambda z[1-(1-\lambda)z]$ lies above its endpoint chord. Beyond that interval the chord is nonpositive. As $z-1\le\delta/2$, we obtain

$$
D_+\ge \lambda^2-\lambda(1-\lambda)(z-1)
\ge \lambda^2-\tfrac12\lambda(1-\lambda)\delta.
$$

Use the mass lower bound for the diagonal increments and $ab\le1/4$ for the possible cross-term loss. This yields

$$
S-S_0\ge (1-\lambda^2)(a-1/2)^2+
\frac{(1-\lambda)(1-2\lambda)}{8}\delta .
$$

Both coefficients are positive. Substitution gives equality at the stated point. For strict mixed signature only the infimum survives, by taking both radii down to one at equal masses. At binary arity $S_0=65/256$.

**Restoring boundedness.** For any probability measure on this trace-one two-dimensional family with finite second radial moment, write $M=\mathbb E[\tau^2]$. Pointwise the squared sum of eigenvalue moduli equals their squared difference plus $4|\det(XY)|$. Integrating over two independent draws gives the exact identity

$$
T=2S+\tfrac14(M-1)^2 .
$$

Thus the fixed-line problem is infeasible for $C<2S_0$. For $C\ge2S_0$ the same minimizer is feasible. At $C=2S_0$ strict mixed signature is infeasible. For $C>2S_0$ continuity preserves the strict-signature infimum.

**Countercheck with more competitors.** Freeing the lines permits orthogonal rank-one projections of equal mass with $S=1/4<S_0$ and $T=1/2$. This attains the unrestricted two-atom lower bound from the diagonal terms. Three real unit vectors at angles $0,\pi/3,2\pi/3$ give pairwise squared overlap $1/4$. Their rank-one projections with mass $1/3$ each give $S=3/16$ and $T=3/8$. All these measures also have integrated trace one. They defeat a global interpretation of the fixed-line optimum even with any bound admitting that optimum.

## 4. A conditional test across prefixes

Under `Interfaces/LocalGlobalBridge/Rootless_Global/`, `G308CylinderRefinement.lean` defines `OmegaProjectiveCylinderCurrent` by scalar child summation. `G376CylinderHaarRefinement.lean` defines `omegaCylinderMean` by a uniform child average and proves `omegaCylinderHaar_norm_split`. These are scalar anchors. The following **extra hypothesis** requires a common two-dimensional carrier or specified isometric identifications across levels. Suppose a cylinder of positive mass $m$ splits into positive masses $m_i$ summing to $m$, and the matrix-valued charges $mX$ add. Then

$$
X=\sum_i w_i X_i,\qquad w_i=m_i/m .
$$

This is a martingale condition on the normalized matrices. It is an independent test of a proposed response assignment. A compression, a change of carrier or normalization after averaging requires its own argument.

**Rigidity and its limit.** Expanding the Hilbert–Schmidt squares gives

$$
\sum_i w_i\|X_i-X\|_{\rm HS}^2
=\sum_i w_i\|X_i\|_{\rm HS}^2-\|X\|_{\rm HS}^2
=\tfrac12\left(\sum_i w_i\tau_i^2-t^2\right),
$$

where $t$ is the parent radius. Every child equals the parent if the weighted second moment does not increase, in particular at fixed radius. Fixed trace and inertia alone allow variation. For $\epsilon\ne0$ the equal-weight children $\left(\begin{smallmatrix}2&\pm\epsilon\\ \pm\epsilon&-1\end{smallmatrix}\right)$ average to $\operatorname{diag}(2,-1)$, all of trace one and inertia $(1,1)$, with child radii $\sqrt{9+4\epsilon^2}$.

At depth $k$ use the cylinder probabilities to form $M_k=\mathbb E[\tau_k^2]$. A common bound $T_k\le C$ gives $M_k\le1+2\sqrt C$. Iterating the mean identity makes increments at different levels orthogonal in $L^2$. Thus for $j>k$ the squared $L^2$ distance is $(M_j-M_k)/2$. The sequence converges in $L^2$ on a common probability space. This conclusion needs a uniform bound along the sequence. A separate finite bound at each level gives no such control.

**Two distinct ways to test angles.** Write $B_P=2P-I$, so $\operatorname{tr}(B_P B_Q)/2=2\operatorname{tr}(PQ)-1$.

1. If $P$ is the parent line and $P_i$ the child lines, pairing the traceless mean with $B_P$ gives $t=\sum_i w_i\tau_i(2\operatorname{tr}(PP_i)-1)$. At least one parent-child squared overlap must exceed $1/2$. Assigning every child the adjacent R249 overlap is impossible under this mean rule, even at variable radii.
2. If the overlap $\lambda$ is between **siblings** of a binary split, the mean instead gives
   $t^2=a^2\tau^2+b^2\sigma^2+2ab\tau\sigma(2\lambda-1)$
   for conditional masses $a,b$. If $\lambda\le1/2$, this is at most $\max(a,b)(a\tau^2+b\sigma^2)$. When every split is balanced and satisfies this angle bound, $M_k\ge 2^k M_0$, incompatible with uniform boundedness. For equal radii and equal masses the exact formula is $t=\tau\sqrt\lambda$. At $\lambda=1/8$ even a single admissible parent requires $\tau\ge\sqrt8$.

Neither incidence pattern follows from the adjacent mode. To apply either test one must derive the signed operator, its transport, the mass rule and the incidence of the cuts from the same native response. The symmetric pair spectrum alone gives no direction of time, continuous generator or distinguished state on a common observable algebra.

## 5. Reproducible checks

Run [controls.py](controls.py) with Python 3 and assertions enabled. These are supplementary exact rational checks of the formulae, using a nonorthogonal basis for the direct products. The run covered arities 2 through 129, 384 raw and 256 normalized matrix products, 115,830 variations of the overlap, two radii and mass, the two binary witnesses, a repeated root and the rank-one competitors. The grid includes two additional overlaps for the variational test. A finite grid cannot establish the continuum minimum.
