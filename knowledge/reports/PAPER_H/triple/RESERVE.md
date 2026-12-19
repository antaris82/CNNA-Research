# The cost of remembering which star moved

[Native theorem](CycleReserveDraft.lean) · [Earlier firing rule](../coupling/FIRING.md) · [Exact control](reserve.py)

One bit suffices in an unconstrained classical controller. What must it cost to produce the same alternation by **one additive energy-preserving step** on the real Ω completion with a fixed additive energy-nonincreasing read? Use equal sampling intervals between issued blocks. This tests an implementation of a particular behavior. No decision rule is assumed inside the implementation.

Write $Y_j=U^jY_0$ and $P$ for the read. An actual anchor projection satisfies the read hypotheses by `anchor`. For either polarity of each request use the [four preparations](../coupling/MUTUAL.md) in request coordinates. Put $R,Q$ equal to the packet and residual with the appropriate fixed signs. The three required outputs are
$$
c=z+R+Q,\quad l=z+R-Q,\quad r=z-R+Q.
$$
Choosing opposite branches at successive joint returns, starting upstairs, demands the visible sequence
$$
c,l,c,r,c,l,\ldots
$$
corresponding to $11,10,11,01,11,10$. The visible signal here is the **whole prepared vector**, a stronger requirement than reporting two predicates.

## Six samples already force a reserve

Set $S=Y_0+Y_2$, $D=Y_1-Y_3$. Energy preservation and the parallelogram identity give
$$
E(S)+E(D)=4E(Y_0),\qquad E(S+D)+E(U^2(S-D))=8E(Y_0).
$$
Indeed $D=U(Y_0-Y_2)$. The two terms in the second identity have the same visible output $2c+l-r=2(z+2R)$. Contractivity therefore forces
$$
E(Y_0)\ \ge\ E(z+2R)=1+4E(R).
$$
The last equality uses actual packet orthogonality. This holds without full recurrence, invertibility or an assumption of linear time evolution between samples. The native `ledger`, `shift`, `reserve` and `lower_bound` prove the symbolic inequalities for the specified request coordinates at any polarity. Reversing the sign on $D$ throughout gives the analogous analytical bound with $Q$. For six output errors of norm at most $\varepsilon$ the same argument gives $\|Y_0\|\ge\|z+2R\|-2\varepsilon$ because each compared output uses four samples with unit coefficients.

The following numerical and dimension claims are analytical for the [finite Gram realization](../coupling/DETECTOR.md), with mutually orthogonal $z,R,Q$ of energies $1,1/2,1/4$. The full energy must be at least $3$ for visible energy $7/4$. For an orthogonal projection this requires at least $5/4$ in the unobserved part at each visit. Equivalently a unit global preparation reproducing the shapes with a common scaling can retain at most $7/12$ of its energy in the read.

## Sharpness and dimension

Use an orthogonal visible and hidden decomposition. Add to $c,l,c,r$ the respective hidden vectors on three orthonormal axes
$$
(1,0,1/2),\quad (0,1,-1/2),\quad (-1,0,1/2),\quad (0,1,1/2).
$$
The four resulting vectors have Gram matrix with diagonal 3 and every off-diagonal entry 1. Cyclically permuting them preserves that Gram matrix and extends by identity on their orthogonal complement to an orthogonal step. The visible alternation is exact indefinitely at the lower bound. This construction prescribes the extension.

**Seven consecutive samples require at least three independent hidden directions**, even without the energy optimum. First consider four-periodic full vectors. Their mean, alternating mean, half even difference and half odd difference are mutually orthogonal because $U$ fixes the first, negates the second and rotates the last pair by a quarter turn. The visible components in that order are
$$
z+(R+Q)/2,\quad (R+Q)/2,\quad 0,\quad R-Q.
$$
The even difference is nonzero and purely hidden, since it is carried to the odd difference. Among the three nonzero visible components the pairings are $3/16,1/8,1/8$. The corresponding hidden components have strictly negative mutual pairings. They cannot all lie on one real line. All are orthogonal to the hidden even difference, proving the bound.

Suppose now that only seven samples $c,l,c,r,c,l,c$ are given and their hidden components span at most two dimensions. The three successive differences $U^j(Y_4-Y_0)$ for $j=0,1,2$ are hidden. Their span is invariant under $U$. Indeed the first is zero, the first two are dependent, or the first two already span the available plane. In each case the isometry maps that finite span onto itself. Its orthogonal complement is therefore invariant too. Removing the span from every state preserves all visible samples and makes the fourth state equal the initial one. The resulting four-periodic orbit still has hidden dimension at most two, a contradiction.

## How many sites could carry this clock?

Suppose a real one-parameter orthogonal group arises as strong limits of arbitrary words on a **fixed finite connected set** $S$ of stars as in [CONNECTED](../coupling/CONNECTED.md). At an equal interval let $U$ be its step. The group square law fixes all external rows and gives determinant $+1$ on the $|S|-1$ internal edges. Assume a fixed bounded linear read gives the indicated alternation forever.

The orbit lies in the internal edge space plus at most one fixed external direction. The averages of $U^{4k}Y_0$ for $0\le k<N$ have a converging subsequence there. Its limit is fixed by $U^4$ by telescoping, and its orbit has the same four visible values. The alternating mean and odd difference above are visibly nonzero. Thus the internal action has a $-1$ eigenvector and an orthogonal quarter-turn plane. It needs at least four internal dimensions, since a single additional negative eigenvalue is incompatible with positive determinant on a three-dimensional space already carrying a quarter turn. Hence
$$
|S|\ge5 .
$$
For freely chosen encoding and read, five sites reach the dimension threshold at the level of limiting maps. In the sharp cyclic lift above place the constant direction externally, the alternating direction on one internal axis and the quarter-turn plane on two more. Use the fourth internal axis to pair the alternating direction in a half-turn plane. Extend by identity and interpolate both plane angles linearly in the group parameter. A fixed orthogonal change of coordinates transports the read along with this embedding. The connected-site theorem realizes each group element separately under external control. It gives no single native execution, no identification of this decoder with a specified regional projection, and no reason for the required sampling times.

Three sites still permit a rotation. What fails on three or four is this particular four-block history at equal intervals with fixed linear observation and a common group of the specified strong limits. Unequal durations, nonlinear previews, moving preparations and larger open systems remain possible.
