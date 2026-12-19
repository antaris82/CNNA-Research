# CL-208 · Can the same transport rule distinguish two preparations?

**Result.** Yes in the following finite comparison. The rule is a hypothesis guided by the mismatch in [the September source](../ORIGINS.md), Eq. (5.14). Its dependence on the state, the graph and its positive coefficients are inputs. Relative signs alone are enough to distinguish the resulting transport even when the initial edge mismatches are identical. We have no derivation of this rule from the Ω dynamics. The calculation does not identify a spacetime curvature or a gravitational source.

## A proposed law and why it is admissible

Use a finite graph with undirected edges, counting each once. Every vertex carries a copy of the same four-frame with $B(x,y)=x^T\eta y$, $\eta=\mathrm{diag}(1,-1,-1,-1)$. Choose future unit vectors $u_x$. Write $L_{xy}:x\to y$ for proper orthochronous transport, $L_{yx}=L_{xy}^{-1}$, and

$$
v=L_{xy}u_x,\quad w=u_y,\quad c_{xy}=B(w,v),\quad
J=\sum_{\{x,y\}}(c_{xy}-1).
$$

Equal edge weights remove one possible cause of a difference. All times are dimensionless. Consider the autonomous law with common positive rates $\gamma,\kappa$,

$$
F_y=\sum_{x\sim y}(v-c_{xy}w),\qquad
\dot u_y=\gamma F_y,\qquad
\dot L_{xy}L_{xy}^{-1}=\kappa K(w,v),\qquad
K(w,v)=(wv^T-vw^T)\eta .
$$

The first term descends $J$ in the positive tangent metric $-B$. For the link, the simple bivector in the span of $w,v$ gives $K(w,v)v=w-c_{xy}v$, the corresponding steepest alignment of the arriving vector with the receiver. This chooses a pure boost in their plane, acting trivially on the orthogonal directions, with zero rate at coincidence. Other rates and additional stabilizer rotations are possible. Even the choice to dissipate $J$ needs justification as a physical model.

**Constraint checks.** $B(w,F_y)=0$ and $K^T\eta+\eta K=0$. Reversing the link gives $K(u_x,L_{yx}u_y)=-L_{xy}^{-1}K(w,v)L_{xy}$ as required by differentiating the inverse. The future sheet and the identity component are preserved by continuity. Independent time-independent vertex transformations $g_x$ send $u_x\mapsto g_xu_x$, $L_{xy}\mapsto g_yL_{xy}g_x^{-1}$ and $K\mapsto g_y K g_y^{-1}$. A time-dependent gauge would require a temporal connection. Given initial lifts, smooth link paths lift locally through the spin double cover, with the opposite link taken as the inverse. This does not select the initial central signs.

The smooth finite-dimensional ODE has a unique local solution. Differentiating $J$ gives

$$
\dot J=\gamma\sum_y B(F_y,F_y)-\kappa\sum_{\{x,y\}}(c_{xy}^2-1)\le0 .
$$

Indeed the two state derivatives collect into the first sum and the moving link contributes $B(w,K(w,v)v)=1-c_{xy}^2$. Thus $\dot J\le-2\kappa J$ during existence. There is also no finite positive-time blow-up. The hyperbolic speed at each vertex is at most $\gamma\sum_{x\sim y}\sqrt{c_{xy}^2-1}$, bounded by the initial $J$ and degree. On a bounded time interval all $w$ stay in compact hyperbolic balls, as do the $v$ by their bounded rapidities relative to $w$. Thus $K$ stays bounded, and the linear matrix equation bounds $L$ and its inverse. ODE continuation applies. The resulting relaxation cannot sustain a periodic orbit with $J>0$.

## Controls before coupling

For the fixed-link experiment set $\kappa=0$. All rest states and identity links give a stationary configuration. Change just one link on a simple cycle to a boost of rapidity $\lambda\ne0$, keeping the initial rest states. Its endpoints have tangent mismatch of magnitude $|\sinh\lambda|$ each. Initially $\dot J=-2\gamma\sinh^2\lambda<0$, a change visible on the gauge quotient. This is the driven experiment of §5.2. At identical initial data the moving-link law adds $-\kappa\sinh^2\lambda$ to this derivative.

For a separate test of the return effect on the **state** at fixed initial data, subtract the frozen-link state acceleration from the coupled one. The difference at $y$ is

$$
-\gamma\kappa\sum_{x\sim y}c_{xy}(v-c_{xy}w).
$$

Only $\dot L_{xy}$ changes at that instant. Its contribution to $\dot v$ is $\kappa(w-c_{xy}v)$ and to $\dot c_{xy}$ is $\kappa(1-c_{xy}^2)$. In the single-boost example the initial derivative of the invariant squared state speed $-B(\dot u_y,\dot u_y)$ therefore changes by $-2\kappa\cosh\lambda\,\gamma^2\sinh^2\lambda$ at either endpoint. This tests the return direction without referring to a chosen coordinate component.

## Identical edge data, different loop evolution

Use a four-cycle oriented $0\to1\to2\to3\to0$, flat initial links and the same law for both preparations. Choose $a>0$, $h\ne0$, $a^2-2h^2=1$. In the same frames put

$$
u=(a,h,h,0),\quad y=(a,-h,h,0),\quad
z=(a,-h,-h,0),\quad w=(a,h,-h,0).
$$

Compare $(u,y,z,w)$ with $(u,y,u,y)$. Each state has Lorentz square one and native positive squared norm $a^2+2h^2$ in its orthonormal embedding. Every adjacent pair has $c=a^2$. These are real relative signs. The two configurations differ in longer-range correlations and are not assumed gauge equivalent. An equivariant law could not distinguish gauge-equivalent preparations by loop traces.

The [native file](HFeedbackDraft.lean) proves that the three sign changes are actual visible response operations on the marked frame (`spin_actual_preparations`). It verifies equal forms and edge tests, and computes the sum of the oriented bivectors using G645 `r175Wedge`. With coordinate numbering 1 through 4, the square has only component $b_{23}=-8h^2$, whereas the retracing pattern gives zero. This uses exactly the four-state prescription. No independent link velocity is inserted.

Let $H=L_{30}L_{23}L_{12}L_{01}$. At the identity its derivative is $\kappa$ times the bivector sum acting with $\eta$. For the alternating pattern, uniqueness and the symmetries preserving the two vertex classes make all links from the first class to the second equal. Thus $H=I$ at every time. For the square $\dot H(0)$ is a nonzero spatial rotation generator. Since $\operatorname{tr}(\dot H H^{-1})=0$, one has $\operatorname{tr}\ddot H(0)=\operatorname{tr}(\dot H(0)^2)$, giving

$$
\operatorname{tr}H(t)=4-64\kappa^2h^4t^2+O(t^3).
$$

In particular the two holonomies are not conjugate for sufficiently small positive time. At $a=3,h=2,\kappa=1$ the coefficient is $-1024$. The independent [matrix calculation](controls.py) verifies the generator, inverse, vertex-gauge and descent identities using rational arithmetic. The analytic passage to finite time, the ODE and its lift are separate from the Lean algebra.

## What survives the original criteria?

The rule satisfies the finite covariance, reversal, nonstationarity and mutual-response tests for the stated data. Starting from the completely symmetric rest configuration with identity links it stays there. It dissipates the prescribed mismatch. It supplies neither an origin of the initial structure nor persistent mismatch, quantum dynamics or a dimensional scale. The graph uses the combinatorics of a square. Identifying its links with the [native marking changes](../rectangle/README.md), deriving the velocities from Ω, comparing different refinements and constructing a compatible soldering map all remain open. No relation of $J$ to stress-energy has been assumed.
