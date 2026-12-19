# CL-213 · Does the construction select a transport?

These are analytical deductions on the native real edge representation at `2361ca5bdaed15169aca0bb09370219620d48826`. We retain the root, child label and successor arities of [the clock experiment](CLOCK.md). No spatial momentum, continuum manifold, external clock or random input is needed in this section.

## A rigidity criterion using the old component

Let $L_p$ be the real adjacent plane with orthonormal frame $w_p,y_p$, $J_pw_p=y_p$, $J_py_p=-w_p$. Let $B_p$ be the rank-one base read on that plane, extended by zero. The [operator formula](CLOCK.md) gives $B_p=-P_pJ_p^2P_p$. Put $q>p$ and $a=\langle w_q,w_p\rangle=(p-1)q/[p(q-1)]>0$.

The following requirements fix a **unique** real isometry $T:L_p\to L_q$.

1. Preserve the base read, $TB_p=B_qT$.
2. Carry the oriented relation, $TJ_p=J_qT$.
3. Among admissible transports minimize the displacement of the older unit, $\|Tw_p-w_p\|$.

Indeed the first condition leaves $Tw_p=\pm w_q$, and the second fixes the same sign on $y_p$. The displacement squares are $2\mp2a$. The unique minimizer is precisely the existing chart transport. Equivalently require positive overlap on the base line. Simultaneously changing the sign of both complex structures leaves this test unchanged. The sign of the individual complex structure is addressed in [SIGN.md](SIGN.md). Dropping condition 2 leaves the sign of the second vector free. In fact **conditions 2 and 3 alone imply condition 1**. Since $y_q\perp L_p$, the projection of $w_p$ into $L_q$ is exactly $a w_q$. For an isometry intertwining $J$, write $Tw_p=\cos\beta\,w_q+\sin\beta\,y_q$. Its squared displacement is $2-2a\cos\beta$. Minimization therefore forces $Tw_p=w_q$, which determines both columns by condition 2. Narrowing the admissible set to preserve the base read is unnecessary.

The metric test has a version that uses all successive arities. Since $a_{p+1,p}=1-p^{-2}$, the selected displacement on the old unit is $\sqrt{2}/p$. The other choice tends to two. With exact preservation of the base read, vanishing old-unit displacement therefore fixes this sign eventually. It cannot fix a finite initial segment without a local convention. By contrast $y_q\perp L_p$ and $\|y_q-y_p\|=\sqrt2$. Uniform small displacement on *both* columns is impossible.

**How precise must selection be?** Under condition 2 alone the excess over the minimum squared displacement is $2a(1-\cos\beta_p)$. For principal angles, an excess $o(p^{-2})$ implies $\beta_p=o(1/p)$, hence $\sum_{p=N}^M |\beta_p|\to0$ for bounded $M/N$. This is sufficient for the same clock on each bounded chord-time interval. Merely requiring $O(p^{-2})$ is insufficient. Choose $\beta_p=\gamma/p$ for a fixed real $\gamma$. The per-step displacement still vanishes and the excess is asymptotic to $\gamma^2/p^2$ for nonzero $\gamma$. In the convention of [CLOCK §2](CLOCK.md), the transfer phase $+\beta_p$ combines with the double step $-\theta_p$. The total phase becomes $(\gamma-4)\log((M+1)/N)+O_\gamma(1/N)$. Even a stationary or reversed limiting clock is possible. The rotated transport is also a finite R181 expression, by multiplying $T$ on its target by $\cos\beta_p I+\sin\beta_p J_{p+1}$ on that plane. Exact base-read preservation forbids this continuous freedom. This comparison concerns local rotations of the transfer rule at fixed response steps.

**The unnormalized formula also converges.** Define $M_{pq}=B_qB_p-J_qB_qB_pJ_p$. It equals $a_{qp}T_{pq}$ by [CLOCK §2](CLOCK.md). Its successive scalar factors telescope,

$$
\prod_{p=N}^{M}(1-p^{-2})=\frac{N-1}{N}\frac{M+1}{M}.
$$

Thus even without division by the overlap the error on a unit input in the active plane is at most $1/N$ for any number of successors, including interleaved plane rotations. This still uses normalized commutators and the chosen sum of two terms. Each unnormalized transfer is contractive.

## Two controls on what an inclusion preserves

Ordinary orthogonal projection from $L_p$ to $L_q$ has matrix
$$
a\begin{pmatrix}1&\lambda_p/h_p\\0&0\end{pmatrix}.
$$
Indeed $y_q\perp L_p$ by [the successive detail theorem](RefinementOrderDraft.lean). Also $D_{p+1}\le D_q$, $D_q w_q=0$ by `p3az_stage_zero` in `PHASE_III/Phase3_0050/EdgeProfiles.lean` and $h_py_p=\lambda_p w_p-D_{p+1}w_p$. This gives the other entry. The projection loses a direction. It cannot preserve the complex relation.

There is an alternative characterization. Take the ordered product of the two rank-one reads in chronological order, meaning apply $B_p$ then $B_q$ with no sign flip. Its map on the old line has a unique isometric factor in its polar decomposition since the overlap is nonzero. Extending that factor by $J$ gives exactly $T_{pq}$. The product itself need not be a positive operator. The choice to preserve the old read and its signed partner is stronger than preserving the endpoint probability of one read.

## A reversible implementation on the full carrier

For fixed $p<q$ the chart identification also admits a real orthogonal extension expressible using finite sums, products and real scalings of sector operators (G685). Write $T=T_{pq}$ extended by zero, $C=TB_p=|w_q\rangle\langle w_p|$, $F_p=-J_p^2-B_p=|y_p\rangle\langle y_p|$, and similarly $F_q$. Define

$$
H_1=I-\frac{B_p+B_q-C-C^*}{1-a}.
$$

This is reflection in the hyperplane perpendicular to $w_p-w_q$ since its squared length is $2(1-a)>0$. Thus $H_1w_p=w_q$. It fixes $y_q$ by orthogonality. Now $z=H_1 y_p$ is a unit perpendicular to both $w_q$ and $y_q$. Put $C'=TF_pH_1=|y_q\rangle\langle z|$ and

$$
H_2=I-(H_1F_pH_1+F_q-C'-C'^*).
$$

This reflects perpendicular to $z-y_q$, whose squared length is two. It takes $z$ to $y_q$ and fixes $w_q$. Therefore $H_2H_1$ agrees with the unique transport on the entire active plane and is the identity off $L_p+L_q$. The expression uses no arbitrary basis of the complement. This is a finite **algebra** expression. Realization as a primitive history of sector reflections alone, a unique extension and autonomous execution remain unproved. The nearly parallel first columns also make the displayed first formula sensitive to approximation when $p$ grows.

## What it takes to read the time

The changing arity adds no external phase under this transport. With one double response at each birth, the clock has angle $4\log((M+1)/N)+O(1/N)$ in the stated sign convention. A common directed rotation results even without fitting individual arity ratios. If a family of fixed-coordinate real matrices is to remain invariant **under that limiting rotation too**, it must commute with $J$, by evaluation at a quarter turn. Its elements are exactly $aI+bJ$ in the two-dimensional chart, with symmetric part $aI$. Real component reads are covariant, generally nonstationary. A scalar phase on one complex line has no observable effect by conjugation on that line alone.

An unused orthogonal sector provides a relative-phase control. Choose a unit there fixed by the rotations and these extensions, for example on a sibling subtree disjoint from the entire base cone. In the complexification use the negative-phase eigenline together with this stationary line. The limit has generator $\mathrm{diag}(0,1)$, and the balanced superposition tested against itself gives $(1+\cos t)/2$. The extra reference, branch and identification are stated inputs. The conjugate branch also exists in the complexified real system. No construction here selects a unique global vacuum or the time component of a future four-momentum. In fact retaining this transition as an exact nonzero-frequency eigenobservable falls under [the continuous boost obstruction](../POINCARE.md).

The distinction that survives all tests is between **availability**, **uniqueness under given preservation tests** and **execution by the update law**. Only the first two have been established for this transport.
