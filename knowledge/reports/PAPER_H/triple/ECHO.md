# A fixed word with an operator-norm clock on two consecutive edges

**Analytical result in the real edge Hilbert space.** The [earlier construction](../transport/MIX.md) produced strong convergence for programmed words with different counts and widths. Here the same finite sequence of 28 native letters at three sites is repeated forever in a trial. Its difference quotient converges in **operator norm** on the full carrier. Two external choices are essential. We choose the sites and prescribe the word. Its duration can then be calibrated by its own action. No claim of intrinsic selection of this schedule is made.

## The word

Take consecutive edges $e=(u,j)$ and $f=(v,k)$ with $v=u\cdot j$ and $w=v\cdot k$, using the same notation for their unit vectors. Keep $u,v,w$ and the comparison pin fixed. For actual widths $2\le q<m<l$ with $j,k<q$, use
$$
 A=W_u(q,q),\qquad B=W_v(m,m),\qquad C=W_w(l,l).
$$
These are **equal-width turns at each site**, allowed by [WordBound.admissible](../reactivation/WORD.md). The widths increase *between sites*. This differs from a strict parent-to-child arity increase inside each letter. In fact $W_s(p,p)$ is $I-2P$, where $P$ projects onto the visible root contrasts at $s$ of width $p$. The child sum is a subprojection of the base projection, and their difference is precisely the contrast projection by the [orthogonal decomposition](../coupling/BLOCK_LIMIT.md). Each letter is involutive.

Write $[U,V]=UVU^{-1}V^{-1}$ for group commutators with rightmost action first. Define
$$
 X=[A,B],\qquad Y=[B,C],\qquad Z=[X,Y],\qquad L=[Y,Z].
$$
Inverses of words are just reversals. Deleting adjacent equal letters gives `BCBCABACBCBABACBCBABABCBCABA` in **operator order**. The tested schedule samples after each $L$. In particular no inverse letter, fitted angle or initial angular calibration enters the rule. Removing any one site collapses $L$ to the identity.

With $\rho_p=1-1/p$, define
$$
 d=1/q-1/m,\quad h=1/m-1/l,\qquad
 \delta=64\,\frac{\rho_q\rho_m}{\rho_l}\,d h .
$$
Let $J=f\otimes e-e\otimes f$ act by $Je=f$, $Jf=-e$, zero on the orthogonal complement. We prove uniformly over the wider arities
$$
 \left\|\frac{L-I}{\delta}-J\right\|_{\rm op}=O(q^{-1/2}).
$$

## The exact two-plane reductions

Write $P_A,P_B,P_C$ for the three contrast projections. Let $a,b$ be the **negatives** of the unit evaluation contrasts along $e,f$ at their respective widths, in the sign convention of [MIX section 1](../transport/MIX.md). Thus $\|a-e\|=\sqrt{2/q}$ and $\|b-f\|=\sqrt{2/m}$. Put
$$
 x=P_Ba,\quad y=P_Cb,\quad \sigma=\|x\|,\quad \tau=\|y\|,
 \qquad r=x/\sigma,\quad s=y/\tau.
$$

At any vertex write $H_i(p)$ for outgoing edge $i$ and its uniform $p$-ary continuation together. The $H_i(p)$ are orthogonal with squared norms $1/\rho_p$. Their zero-sum combinations give the contrast span. The unit evaluation vector with our sign is $H_j(p)-p^{-1}\sum_{i<p} H_i(p)$. For a contrast $g=\sum_{i<p}\nu_iH_i(p)$ the pairing with that unit is $\nu_j/\rho_p$. The actual outgoing drop on branch $j$ is $\nu_j$. Below $v$ the continuation of $a$ is $\rho_q R_v(q)$ where $R_v(q)=q^{-1}\sum_{i<q} H_i(q)$. The [radial Gram identity](../transport/FINITE.md) gives
$$
 x=\rho_q\sum_{i<m}\left(\frac{\mathbf 1_{i<q}}q-\frac1m\right)H_i(m).
$$
Indeed $H_i(q)$ pairs with $H_i(m)$ by $1/\rho_m$. The same formula applies one vertex later for $y$. In particular
$$
 \sigma^2=\rho_q^2 d/\rho_m,\qquad
 \tau^2=\rho_m^2 h/\rho_l,\qquad
 \eta=\langle a,b\rangle=\rho_q d/\rho_m,\qquad
 \kappa=\langle r,b\rangle=\eta/\sigma=\sqrt{d/\rho_m}.
$$

Since every upper contrast continues below the selected child by a multiple of the same radial vector, $P_BP_A=x\otimes a$ and $P_CP_B=y\otimes b$. Hence $X-I$ is supported on the plane $(a,r)$ and $Y-I$ on $(b,s)$. For example $AB-BA=4\sigma(a\otimes r-r\otimes a)$, and $X-I=(AB-BA)AB$. Both $A,B$ preserve this plane and act there by reflections in the normals $a,r$. The analogous statement holds for $Y$.

The full cross pairing table is
$$
\begin{array}{c|cc}
 & b & s\\ \hline
 a & \eta & \rho_q\tau/(q\rho_m)\\
 r & \kappa & \tau\kappa
\end{array}.
$$
For the last entry use $P_C r=y\langle b,r\rangle$. For the top right entry the continuation of $a$ below $w$ is $\rho_q R_w(q)/q$. In the width-$l$ contrast span the projections of $R_w(q)$ and $R_w(m)$ have mutual pairing $h/\rho_l$, the squared norm of the second projection. This follows by the same subtraction of averages since the first $q$ labels lie in the first $m$. Therefore $\langle a,y\rangle=\rho_q\tau^2/(q\rho_m)$.

Only the lower left entry survives at leading order. More precisely, $\sigma,\tau,\kappa=O(q^{-1/2})$, and every other entry is $O(\kappa q^{-1/2})$. For the top right use $d\ge1/(q(q+1))$, which bounds $1/(q\kappa)$ uniformly even for consecutive widths. Each pair of axes has a uniformly conditioned Gram matrix for large $q$.

## How the leading term survives

Use $K(p,t)=p\otimes t-t\otimes p$ and $\epsilon=q^{-1/2}$. On the first plane $AB=-I+O(\sigma)$, as follows by replacing $r$ by the unit along $r-\sigma a$ at cost $O(\sigma)$ in the reflection. The analogous estimate holds on the second plane. Consequently
$$
 X-I=-4\sigma K(a,r)+O(\sigma^2),\qquad
 Y-I=-4\tau K(b,s)+O(\tau^2).
$$
The errors are supported on their respective planes. A product of operators supported on the two different planes gains an extra factor $O(\kappa)$ over the product of their norms, by the cross table and bounded inverse Gram matrices. This factor is essential if $m=q+1$.

Write $\{U,V\}=UV-VU$ for the additive commutator. Then
$$
 \{K(a,r),K(b,s)\}=\kappa K(a,s)+O(\kappa\epsilon).
$$
Indeed the remaining three coefficients are the other entries of the cross table up to signs. Using $Z-I=\{X-I,Y-I\}X^{-1}Y^{-1}$ with $X^{-1}Y^{-1}=I+O(\epsilon)$ gives
$$
 Z-I=16\sigma\tau\kappa\big(K(a,s)+O(\epsilon)\big).
$$
Finally $\{K(b,s),K(a,s)\}=K(a,b)+O(\epsilon)$ because $\|s\|=1$ and its pairings with $a,b$ are $O(\epsilon)$. Hence
$$
 L-I=\{Y-I,Z-I\}Y^{-1}Z^{-1}
 =-64\sigma\tau^2\kappa\big(K(a,b)+O(\epsilon)\big).
$$
All errors here are in operator norm. The coefficient is $64\sigma\tau^2\kappa=\delta$ and $-K(a,b)=J+O(\epsilon)$. This proves the claimed limit with its orientation. Reversing the word changes the sign, without changing the sites or widths.

## An accumulating clock for a single execution

The actual one-block chord $c=\|Le-e\|$ satisfies $c/\delta=1+O(q^{-1/2})$. For a fixed trial the successive chords on this orbit are identical by isometry. For either $b_*=c$ or $b_*=\delta$ one has
$$
 \|L-\exp(b_*J)\|_{\rm op}\le C b_* q^{-1/2}
$$
for large $q$ by the exponential expansion and $\delta=O(1/q^2)$. Thus $L^{\lfloor t/b_*\rfloor}$ converges to $\exp(tJ)$ uniformly on bounded nonnegative time intervals in operator norm. Interval propagators between any two such samples converge as well, by subtraction of counts. This realizes a nontrivial stationary limit with only three distinct widths, consistent with the [rank restriction](../coupling/CONNECTED.md) because the limiting motion is orthogonal. The whole history for each trial is fixed before a comparison time is chosen.

More generally concatenate these blocks on the same three sites in any order of widths, with smallest width at least $Q$. For block $i$ let $b_i$ be its formula $\delta_i$ or its reference chord $\|(L_i-I)e\|$. If $T=\sum_i b_i$, telescoping gives
$$
 \|L_n\cdots L_1-\exp(TJ)\|_{\rm op}\le C T/\sqrt Q.
$$
This holds on every finite interval of the concatenation. Even the carried chords on the trajectory starting at $e$ give the same total up to $O_T(1/\sqrt Q)$ for bounded formula time. In fact the current input is within $O_T(1/\sqrt Q)$ of the ideal rotating unit. Its image under $J$ therefore has norm $1+O_T(1/\sqrt Q)$, so each actual chord is $\delta_i(1+O_T(1/\sqrt Q))$. To sample an entire time range the accumulated budget must still reach that range.

For $(q,m,l)=(q,q+1,q+2)$ the step is asymptotic to $64/q^4$, while $(q,2q,4q)$ gives $8/q^2$. A single block at each strictly increasing integer $q$ always gives a vanishing tail because $dh\le1/(4q^2)$. For example, on $Q\le q<RQ$ with fixed $R>1$, taking $q^3$ blocks per consecutive triple or $q$ blocks per doubling triple gives respective limiting angles $64\log R$ and $8\log R$. These counts are examples of additional assumptions.

For fixed widths this is a discrete autonomous block map. The program and its sampling boundaries remain external. Its individual letters have nonvanishing sign jumps on their outgoing rows by [MICRO](../transport/MICRO.md). The chord calibrates this specific orbit and needs a reference edge. On the fixed complement of the limiting plane the leading chord vanishes. No physical time unit or universal read is selected. On complexification the self-adjoint matrix $iJ$ has both signs on the plane. No positive-energy selection, Lorentz covariance or measurement outcome follows.

[Exact controls](echo.py) compare the reduced action to direct ungrouped contrast reflections on the actual finite radial span. They also test the Hilbert–Schmidt error by $2\operatorname{tr}(I-L)/\delta^2+2-2(\langle f,Le\rangle-\langle e,Lf\rangle)/\delta$. This uses the finite-rank support of $L-I$. The finite checks do not prove the uniform estimate.
