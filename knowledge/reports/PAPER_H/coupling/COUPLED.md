# When the lower turn changes the next upper decision

Take the actual turns $A=W(u;2,3)$ and $B=W(v;3,9)$ at $v=u\cdot0$. Use the signed raw upper edge $e=e_{u,0}$ and the fresh lower edge $f=f_2$, where $f_i=e_{v,i}$. Write $a(x)=\langle e,x\rangle$ and $b(x)=\langle f,x\rangle$. The following calculations use both reflection factors, including the directions invisible to [the squared turns](../transport/JOINT.md). Words below are chronological. For example, $AB$ acts by $BA$ in operator notation.

## A bound before choosing a rule

**Every word $U$ in the two individual turns satisfies $a(Ue)\ge7/23$.** The word may depend on the states encountered. This concerns an arbitrary finite history at fixed views.

Use the [radial profiles and balance test](../transport/FINITE.md). Let $s=e_{u,1}$ and $R_s(p)$ be the uniform continuation below this sibling, excluding $s$. Likewise $R_i(p)$ excludes $f_i$. Put
$$
g=e-s-R_s(3)+\tfrac13\sum_{i<3}(f_i+R_i(9)),\quad
n=\|g\|^2=2+\tfrac12+\tfrac38=\tfrac{23}8,\qquad r=e-g/n.
$$
Both lower projections kill $g$ by row balance and uniform continuation. The upper child sum kills it for the same reason. On the binary base, tests split into the two balanced child sectors and the contrast
$$
V=e-s-R_s(2)+\tfrac12\sum_{i<2}(f_i+R_i(2)).
$$
The child sectors are already covered by arity inclusion. The radial Gram formula gives $\langle g,V\rangle=n$ and $\langle e,V\rangle=1$. Thus **both projections at both sites annihilate $r$**. Every word fixes it. Since $r\perp g$,
$$
a(Ue)=\|r\|^2+n^{-2}\langle g,Ug\rangle\ \ge\ 1-2/n .
$$
Removing the $R_i(9)$ terms gives $n=17/6$ and a floor $5/17>1/4$. This second argument holds simultaneously for **all** lower targets $B_l=W(v;3,l)$, $l>3$, even if the target changes at each turn. The upper pair remains fixed.

Consequently any history starting on the orbit of $e$ can finish **at most one** upper test requiring a factor $1/2$ or less in modulus if the next budget uses the preceding exit read, with only lower turns allowed between budgets. Lower turns fix $e$. Two successes would force a read of at most $1/4$. The same bound allows arbitrary interleaving within a budget. A fresh budget after extra uncounted upper turns need not obey it. It also does not apply to general preparations or a growing upper view.

A weaker bound survives much more freedom. Fix an integer $M\ge3$ and permit every upper $W(u;2,m)$ with $3\le m\le M$ and **every turn anywhere in the cone rooted at $v$**, in any order and at arbitrary widths. Set $g_M=e-s-R_s(M)$ and $n_M=2+1/(M-1)$. Now $e-g_M/n_M$ is fixed by all the lower operations by support alone. Every allowed upper child sum kills $g_M$ because the profile on the sibling is uniform through the entire admitted alphabet. The binary contrast still pairs to $n_M$ by the maximum-width Gram formula. Thus the same argument gives
$$
a(Ue)\ge\frac1{2M-1},\qquad 2^k\le 2M-1
$$
for $k$ successful upper halvings under the same budget convention. No interventions in the sibling cone are allowed. As $M$ grows this estimate alone gives no uniform positive floor.

## A test of mutual activation

As a separate hypothesis, simultaneously evaluate the two single-step tests
$$
0<|a(x)|,\quad |a(Ax)|\le |a(x)|/2
\qquad\text{and}\qquad
0<|b(x)|,\quad |b(Bx)|\le 2|b(x)|/3 .
$$
Each pair of inequalities enables its own site. Apply one enabled turn and reevaluate both from the resulting full state. Stop when neither qualifies. Two enabled turns give two allowed continuations. These are the first fractions of [RELATIVE](../passages/RELATIVE.md) at base widths 2 and 3. We extend the test to a jumping lower view, require positive initial weight and restart after every executed step. RELATIVE itself tests all positive counts with the entry read retained. These are different laws. The evaluations are hypothetical probes without detector dynamics.

Define a hidden tail $T=\tfrac13\sum_{i<3}(R_i(3)-R_i(9))$. For $-1\le t\le1$ let $x_t=e-f+tT$. Its squared norm is $2+t^2/8$. The paired inputs $x_t,x_{-t}$ have identical signed rows at **both** sites. Normalizing leaves the tests invariant. In fact $B^3x_t=x_{-t}$, and their entire isolated lower row histories coincide.

| Prefix from $x_t$ | $a$ | $b$ | Next $a$ under $A$ | Next $b$ under $B$ |
|---|---:|---:|---:|---:|
| Empty | $1$ | $-1$ | $5/6-t/16$ | $-1/9$ |
| $B$ | $1$ | $-1/9$ | $1/2+t/16$ | $-1/9$ |
| $BA$ | $1/2+t/16$ | $-1$ | $5/6+t/16$ | $-5/18+t/48$ |
| $BAB$ | $1/2+t/16$ | $-5/18+t/48$ | $17/32-17t/256$ | $-4/9+t/24$ |

For $-1\le t\le0$ the unique run is $BAB$ and then stop. For $0<t\le1$ only $B$ executes. The inequalities deciding both outcomes are strict away from $t=0$. The lower turn protects the current upper read exactly while changing the next upper return. When the upper turn executes, it restores the lower amplitude from $-1/9$ to $-1$, enabling the lower site again. The operator law itself remains fixed.

With $e+f$ instead, the two predicted reads are $1/6$ and $1/9$ and both sites qualify. The branch $A$ stops immediately. The branch $B$ enables only $A$ next and $BA$ reaches another choice. Thus the rule gives mutual activation on an open set and genuine ambiguity elsewhere. At these fixed views, on the orbit of $e$ only, the previous floor bounds this rule by one $A$. Each consecutive run of $B$ has length at most two because its signed lower read repeats after three turns.

## A difference even with the entry budget retained

Prepare $y$ from $e$ by the word $AABAB$, and $z=B^3y$. These preparations use unrestricted histories. Both have unit norm, upper row $(27/32,5/32)$ and lower row $(-13/96,-13/96,11/96)$. All other entries on those two rows vanish. Every subsequent lower-only row read agrees. Now hold the current $a$ fixed as the entry read and ask for the first isolated upper hit. The cutoff is $216/512$.

| Preparation | First $a$ | Second $a$ | Third $a$ | First hit |
|---|---:|---:|---:|---|
| $y$ | $245/512$ | $391/512$ | $432/512$ | Never |
| $z$ | $191/512$ | $337/512$ | $432/512$ | 1 |

The upper read is three-periodic in isolation. Thus observing both signed rows, even with access to the entire isolated lower row sequence, fails to determine the upper stopping decision. This gives a precise obstruction to closing an evolution on those observations. No probabilistic outcome or elapsed physical time has been derived.

## Exact reduction for the tables

Write $H_i=f_i+R_i(3)$, $K_i=R_i(3)-R_i(9)$ and $d=(1,1,-2)/6$. Use nine vectors in this order
$$
e,\ L=s+R_s(3),\ Z=R_s(2)-R_s(3),\ J=\tfrac12\sum_{i<2}(R_i(2)-R_i(3)),\
S=\tfrac13\sum_i H_i,\ T,\ h=\sum_i d_i H_i,\ k=\sum_i d_i K_i,\ f .
$$
The squared norms are $(1,3/2,1/2,1/4,1/2,1/8,1/4,1/16,1)$. The only nonzero mixed entries are $\langle S,T\rangle=1/8$, $\langle h,k\rangle=1/16$, $\langle f,h\rangle=-1/3$, $\langle f,S\rangle=1/3$. For $P_C$ the orthogonal projection onto the listed span, the exact restrictions are
$$
A=(I-2P_V)(I-2P_{Z,J,h}),\qquad
B=(I-2P_h)(I-2P_{T,k}),\qquad V=e-L-Z+J+S+h .
$$
Indeed the binary child projections vanish on this span by balance, symmetry in the old labels and the radial Gram formula. The upper child sum projects onto $Z$ at the sibling and $J,h$ at $v$. In particular $J$ and $h$ are separate directions. The lower base projects onto $J,h$, the lower child sum onto $J,T,k$ by the [cone calculation](../transport/FINITE.md). The common $J$ cancels. These formulas preserve the span. Each active two-plane has squared overlap $1/4$ between reflection axes. The raw read at its own site thus has period dividing three, since its edge unit is orthogonal to the child sum and has no component on the remaining sign-flip directions. The same holds for all lower row reads here by symmetry or the matrix formulas. The tail satisfies $BT=-T$.

[Exact rational controls](paired.py) check these restrictions against a separate radial Gram computation and verify the tables. The arguments here are analytical. They include no Lean verification of the new cone calculations.
