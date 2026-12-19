# A fixed upper cut and a moving upper cut give different limits

[Finite grid and regional equality](SWAPS.md) · [Edge basis and mode formulas](../transport/MIX.md) · [Fixed-edge density](../reactivation/LIFT.md)

This is an analytical argument on the ordinary real Hilbert realization of the named energy completion. Fix one actual arity $q\ge2$. Each chosen node $u$ runs **once**, ancestors before descendants, with

$$
D_u=P_{u,q},\qquad E_u=\sum_{i<q}P_{u\cdot i,q+1},
\qquad W_u=(2D_u-I)(2E_u-I).
$$

All comparisons use one pin. The finite support is an input. Within that support the output is independent of the admissible order by `ScheduleSwap.grid_equal`.

## Fixed upper cut

Fix a vertex $b$. Over the directed set of finite subsets of its **whole** descendant cone, ordered by inclusion, the products converge strongly to an onto isometry. There is no bound on the number of ambient children.

First delete the edges with labels at least $q+1$ for the purpose of grouping the calculation. The removed edge coordinates are fixed by every turn. The remaining graph in the cone splits into rooted $(q+1)$-ary components. Each $W_u$ acts only in its own component, since both projections are supported there. It suffices to prove strong convergence in one component. The direct sum then follows by finite approximation and norm one. The same holds for the inverses.

Take a finite edge input in one component and choose $d$ strictly above its largest source depth numerically. Once the support includes every vertex of depths $0,\ldots,d-1$, execute those finitely many events first, in increasing depth. Call the resulting state $z$. Every still deeper site $u$, meaning depth at least $d$, has the following property **immediately before it acts**. The state is invariant under every permutation of the first $q$ child subtrees at any node $v$ at or below $u$.

Indeed these permutations fix the input. All earlier sites are strict ancestors of $u$ or in disjoint branches. Their turns commute with each of these permutations. For an ancestor, a sector of arity $q$ or $q+1$ is either untouched or mapped onto itself. This follows directly by permuting the sector's balanced Haar blocks, whose closed span gives its projection by [R249 block density](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockDensity.lean). A child summand at the permutation center is also mapped onto itself. The statement only uses permutations of the first $q$ children.

Consequently $D_u$ kills the current state. Each balanced $q$-block in this sector averages to zero under the finite permutations at its own center, by the zero sum of its amplitudes. The current state pairs to zero with every such block. Moreover $E_u$ preserves the same invariances, since the permutations at $u$ permute the summands and the others preserve them. Thus $D_u$ also kills the $E_u$ image. On this particular input the remaining turn therefore acts as $I-2E_u$.

All such replacement factors commute. Their summands have the **same** arity $q+1$, so their cones are nested or disjoint. The corresponding projections commute by [nested projection laws](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G556HaarCompletionProjectionGeometry.lean) and [disjoint locality](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G705HaarRegionalAlgebraNet.lean). The replacements concern the value along an admissible execution. They are not operator identities on unrestricted inputs.

For $L\ge d$, compare any two supports containing all vertices through depth $L-1$. Cancel the common commuting factors after depth $d-1$. The differing factors act only on edge coordinates with source depth at least $L+1$. The distance of the two outputs is therefore bounded by twice the norm of this tail of the **fixed** state $z$. This tends to zero. Density and norm one extend the strong limit to all inputs. For the inverse products, a finite edge input is fixed by all inverse turns of depth at least $d$ when they run first in reverse order. Thus the inverse outputs eventually agree exactly. Both strong limits are mutual inverses by the common norm bound.

The same conclusion holds for any fixed finite range of consecutive arity layers under the product order of [SWAPS](SWAPS.md). Execute layer by layer and use convergence of finite products of uniformly bounded maps. No uniformity as the number of layers grows is asserted.

## Removing the upper cut

On the entire rootless Ω the finite-subset net at even a **single** arity layer fails to converge weakly. There is a witness that retains the distinction after forgetting an overall sign.

Take $v$ on the zero-labelled spine, $a=v\cdot q$ and $b=v\cdot(q+1)$. Write $w_{r,j}^{p}$ for the unit R249 evaluation contrast at $r$ in arity $p$ pointing along $j$. Consider

$$
x=w_{a,q}^{q+1},\qquad y=w_{b,q}^{q+1}.
$$

These unit vectors are orthogonal by disjoint support. The following holds for **every** $u$.

* If $u$ is a strict ancestor of $v$, then $E_u x=x$. The first step towards $v$ has label zero, and the remaining path to $a$ uses only zeros and the label $q$, all admitted by arity $q+1$. The parent sector of arity $q$ omits the label $q$, so $D_u x=0$. Hence $W_u x=-x$.
* At $v$ neither projection reaches $a$, since $E_v$ starts only at the first $q$ children. At $a$ the mode $x$ has equal amplitudes on the first $q$ children and radial tails in each selected subtree. Thus $D_a x=0$ by the same balanced-block argument, and $E_a x=0$ by radiality at its child centers and below. At strict descendants of $a$ the restriction of $x$ is radial in arity $q+1$ or zero, so both projections kill it. Disjoint cones act trivially.
* For $y$ the argument at and below $b$ is identical, and even the strict ancestors of $v$ omit the label $q+1$ in both projections. Thus every turn fixes $y$.

For $z=(x+y)/\sqrt2$ and finite support $F$, let $k(F)$ count the strict ancestors of $v$ in $F$. The exact return is

$$
\langle z,U_F z\rangle=\frac{1+(-1)^{k(F)}}2.
$$

Beyond every finite support one can add a further strict ancestor, reversing the answer between zero and one. The square of this read also changes. Only relative signs are at issue. On this two-dimensional witness sector, increasing exhaustive sequences can be chosen with either eventual parity or oscillating parity by adding zero, one or two new ancestors as required. This is a counterexample to convergence independent of the upper cut, without ruling out a specified boundary prescription, changing arities or another execution law.

In particular, extending a region only downward and extending it toward the missing root are distinct tests. The fixed-width witness uses the label $q$ and therefore moves if $q$ changes. It cannot be silently used as a fixed input to refute a simultaneous arity limit.
