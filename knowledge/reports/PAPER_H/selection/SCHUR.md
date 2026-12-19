# Two floating centres with a shared unit edge

[JoinedSchurDraft.lean](JoinedSchurDraft.lean) · namespace `LocalStar.Rootless.JoinedSchur`

## Boundary of the calculation

Take $q=\operatorname{step}(p,c)$ in Ω. Retain the outgoing edges labelled $c::C$ at $p$ and $D$ at $q$. For the simple graph interpretation both lists of outer labels $C,D$ are duplicate-free and nonempty, and $c$ is absent from $C$. The edge $pq$ occurs once. Fix rational voltages $a_i$ on the $C$ children of $p$ and $b_j$ on the $D$ children of $q$. Only $x=U(p)$ and $y=U(q)$ vary. No incoming edge of $p$, other child, load or exterior ground enters the energy. The lists select finite views. With repeated entries the algebra still counts each occurrence, so repetitions change the effective weights. If $c$ is put in $C$, the intended free variation of $y$ with fixed outer traces fails.

`primitive` and `primitive_excess` use the actual `LocalStar.Rootless.omegaMarkedStarEnergy` and the restrictions of one ambient potential $U$. The minimization is over the two free rational variables in the displayed finite network. No global finite-energy extension attaining the minimum is asserted.

## What survives elimination

Let $n,m$ be the two positive counts, $u,v$ the two outer means and $V_C,V_D$ the sums of squared deviations from those means. In particular these variances have no division by the count. The unit-edge energy is

$$
E(x,y)=\sum_i(x-a_i)^2+\sum_j(y-b_j)^2+(x-y)^2.
$$

By `flux`, `solved` and `solve_iff`, the coupled equations $n(x-u)=-(x-y)$ and $m(y-v)=x-y$ have exactly the solution

$$
I=\frac{u-v}{1+1/n+1/m},\qquad X=u-I/n,\qquad Y=v+I/m,\qquad X-Y=I.
$$

Theorems `reduced`, `excess`, `minimal`, `unique` and `primitive_excess` give the entire Schur energy and a certificate of its sharpness. With $r=x-X$ and $s=y-Y$,

$$
E(x,y)=V_C+V_D+I(u-v)+nr^2+ms^2+(r-s)^2.
$$

Each single floating star leaves its own transverse variance. Joining the stars adds one term coupling their means. Two independent outer averages $(u,v)$ minimize the joined energy **if and only if** $u=v$ by `independent_minimal_iff`. Thus arbitrary differences in the transverse patterns can coexist with zero bridge current. For unequal means the independent rule fails even though both outer averages are unique.

The established `LocalStar.Rootless.twoStarOuterB_cross_closed`, `twoStarOuterB_first_group_closed` and `twoStarOuterB_second_group_closed` in `Interfaces/FiniteResponse/Rootless_F0_A0/FiniteSubgraphSchurRealization.lean` already give the finite-tree response matrix when $n=b-1$, $m=b$. The coefficient of $a_i b_j$ from expanding the reduced energy above is $-2/(nm+n+m)$. Halving it gives the existing cross entry $-1/(b(b+1)-1)$ in that case. This coefficient comparison is algebraic commentary. The new Lean result works directly with arbitrary independent positive counts and marked Ω energies. For $b=1$ the first outer side would be empty, outside this draft.

## A test for resonance

One possible solver replaces the left centre by $F_C(y)=(nu+y)/(n+1)$ and the right by $F_D(x)=(mv+x)/(m+1)$. The shared neighbour participates in each average. Theorems `fixed`, `update_error`, `return_error`, `gain_bounds` and `no_unit_return` show

$$
F_C(F_D(x))-X=g(x-X),\qquad g=\frac{1}{(1+n)(1+m)},\qquad 0<g<1.
$$

There is no nonzero unchanged error on this return. The strictly positive scalar gain contracts the error without a sign flip. This does not test other update rules or a frequency-dependent driven system. The observed coupling in the Schur energy by itself supplies neither a resonant mode nor a reason to run this solver physically. A reversible product of reflections on the completed energy space requires its own spectral calculation.

Direct native imports are `Rootless_Global.G145OmegaFiniteHaarCoordinates`, `Rootless_Global.G133OmegaMarkedStarEnergy` and `Rootless_Global.G237FiniteFullSiblingCurrentBalance`. The polynomial rearrangements use the G15 variance identity. The draft compiled with Lean 4.35.0 using one thread and passed targeted replay with `leanchecker -v JoinedSchurDraft`.
