# One algebra for the count, the ladders and the state

The four files here use the native pairing and the quotient domain of [CL-184](../../arm/README.md). Fix a pin and a legal outgoing site. Let $D$ be the union of finite spans of its orthonormal modes. The letter $S$ always denotes the **unweighted** shift in this note.

## CL-192 · Adjoint pairs

[GArmAlgebraDraft](GArmAlgebraDraft.lean) defines an element by two maps $a,a^\sharp:D\to D$ satisfying $B(ax,y)=B(x,a^\sharp y)$. This condition forces linearity and determines the second action from the first. In particular equality on modes suffices. Products compose the first maps in order and the second maps in reverse order. Star exchanges them. The file implements these operations directly and proves the identities used below, without a normed-algebra instance. In coordinates an operator and its transpose must take finite columns to finite columns. Unbounded maps can qualify.

The actual R181 dyads give $E_{ij}$ on $D$ by `line_realized`. On this domain $S^*S=I$, $P=E_{00}$, $Q=SS^*$ and $P+Q=I$. For every adjoint pair $a$ the bottom sandwich is $PaP=v(a)P$, where $v(a)=B(X_0,aX_0)$. The unit of the arm and the global unit need to agree on this domain only.

## CL-193 · Grading and positivity

[GGeneratorDraft](GGeneratorDraft.lean) realizes [the stabilized count](../count/README.md) as the symmetric pair $N$. The conditions $NX_0=0$ and $NS=S+SN$ determine $N$ by induction on $X_j=S^jX_0$. The unit increment fixes the normalization. Its positivity also follows from $N=U_u U_u^*$ at the unit square-root gain. The map $d(a)=[N,a]$ obeys the product rule and $d(S)=S$, $d(E_{ij})=(i-j)E_{ij}$. It reverses the star sign. A complex scalar $i$ is needed for the usual Heisenberg convention.

A state here is a normalized, positive, star-symmetric linear functional over the native ordered scalars. The algebraic ground test is

$$
f(a^*aN)\le f(a^*Na)\quad(a\in\mathrm{Op}).
$$

For $v$ the left side vanishes and the right side is nonnegative. Also $v(d(a))=0$.

## CL-194 · One probe suffices

[GGroundDraft](GGroundDraft.lean) establishes `single_probe_iff` and `ground_iff`. Test only $a=S^*$. Since $S^*N=S^*+NS^*$, this says $f(Q)\le0$. Positivity gives equality. For the Gram form $G(x,y)=f(x^*y)$ a null vector pairs to zero with every other vector. Indeed if $G(x,x)=0$, apply positivity to $-(b+1)x+ry$ with $b=G(y,y)$ and $r=G(x,y)$ to obtain $0\le-(b+1)r^2-r^2$. No division is used. It follows that $f(Qa)=f(aQ)=0$ and $f(a)=f(PaP)=v(a)$. A multiplicative state, if present, must instead have $f(P)=0$ since $S^*S=I$.

## CL-198 · The global state determined by this test

[GVacuumExtensionDraft](GVacuumExtensionDraft.lean) uses a concrete global rank-one response $P_0$ with the action of $P$ on the arm. For a state $f$ on R181 and a state $w$ on the arm, `Compatible` requires $f(a)=w(b)$ for each pair whose actions agree on every arm input. The global vector state $v_0$ at $X_0$ meets this condition with $v$. Conversely, if $w$ passes the ground test, the shared projection gives $f(P_0)=1$. The null form argument at $I-P_0$ and the global rank-one sandwich force $f=v_0$ on **all** R181 classes. No inclusion of the entire arm algebra in R181 or homomorphic compression of all global operators is used.

The actual one-step buffer cycle moves $X_0$ to $X_1$. Its conjugation changes the $v_0$ expectation of $P_0$ from one to zero. This disproves invariance under all inner isometries, while allowing invariance under a specified time group. See [the global comparison](../GLOBAL.md) for a time group that fixes this state.

All four sources are unsealed. The [joint replay](../joint/README.md) covers their imports, hashes and axiom checks.
