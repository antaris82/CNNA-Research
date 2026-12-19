# Can the larger displacement sustain an exchange?

**Analytical result for one fixed pair on the real Ω energy completion.** At the joined resonances, maximizing the next squared displacement permits only finitely many strict changes of leader on every orbit. Any fixed priority on ties therefore ends in a single repeated double turn. Another deterministic tie convention admits an exact six-step cycle. These conclusions concern a proposed execution rule. They have no separate Lean certificate.

## Two simultaneous tests and one move

Use the [adjacent pair](../transport/CHAIN.md) with $F=W_0^2$, $G=W_1^2$. At each state $z$ compare
$$
p(z)=\|Fz-z\|^2/3,\qquad q(z)=\|Gz-z\|^2/3 .
$$
Execute one maximizer. The factor three only simplifies the resonant formulas. Both tests read the same unaltered state. No simultaneous application of two noncommuting maps is assumed. The rule, the move size and tie handling are additional hypotheses.

A move preserves its own score by isometry. The maximum is nondecreasing and bounded by $4\|z\|^2/3$. It increases exactly when the other site strictly overtakes the moving one. This alone allows infinitely many shrinking increases.

## Why strict overtaking stops at arities 2, 3, 9

Use the [four-dimensional reduction](../transport/JOINT.md). Write $(a,b,c,d)$ for the **pairings** with its ordered unit frame $(H,K,c_{\rm axis},t)$. The sole cross pairing is $\rho=1/2$ between the middle axes. These are invertible coordinates on the four-space because its Gram determinant is $3/4$. The axes' two planes are the rotating planes. Both turns rotate by $-2\pi/3$ on their own active planes, with $F^3=G^3=I$ on the entire carrier.

The binary upper contrasts sum to zero, so the upper active plane is exhausted by $H,K$. The orthogonal complement of the four-space is reducing for both maps. There $F$ is identity and $G$ preserves its own displacement. Thus for an arbitrary real input
$$
p=a^2+b^2,\qquad q=c^2+d^2+e
$$
with $e\ge0$ constant on this orbit. This uses the [active-space identity](../transport/JOINT.md) for the double turns. In particular no restriction on the preparation outside the moving planes is needed.

Suppose there were infinitely many increases. Between successive states of strict increase, delete any three consecutive identical letters until none remain. Deletion returns to the same full state and cannot erase an increase since the maximum is monotone. Each surviving interval starts with its unique leader and ends with the opponent of the next unique leader. Concatenation gives an infinite legal word with infinitely many increases and alternating blocks $F^j,G^k$ of lengths one or two.

Let $L>0$ be the limiting maximum. At each block boundary the previous site's score still equals the previous block's initial maximum. Hence **both** scores tend to $L$. The projected states at boundaries are bounded. Every accumulation point admits two consecutive blocks with equality of both scores to $L$ at all three boundaries, by continuity and passage to a subsequence with the same two blocks.

### Finitely many such points

At the middle boundary the radii of $(a,b)$ and $(c,d)$ are fixed at $\sqrt L$ and $\sqrt{L-e}$. Consider an incoming $F^j$ and outgoing $G^k$. Use $b_-$ for the second coordinate obtained by inverse rotation of $(a,b)$ and $c_+$ for the first coordinate obtained by forward rotation of $(c,d)$. The changes in the other plane are $\rho(b-b_-)$ and $\rho(c_+-c)$ respectively. Equality of both scores therefore gives
$$
 b=b_-\quad\text{or}\quad 2c=\rho(b-b_-),\qquad
 c_+=c\quad\text{or}\quad 2b=-\rho(c_+-c).
$$
If either unchanged-coordinate condition holds it cuts one circle by a nonzero linear equation. After that each alternative for the other circle also gives finitely many points. A zero radius already fixes that pair.

If both second alternatives hold, the first determines $c$ linearly from $(a,b)$ and the second determines $d$ since the sine is nonzero. The row giving $c$ has norm $\rho\sqrt3/2$. In the second equation $c_+=-c/2\pm\sqrt3 d/2$, so the row giving $d$ has norm at least
$$
\frac{2}{\sqrt3}\left(2/\rho-\frac32\,\rho\sqrt3/2\right)>1 .
$$
The rows have different lengths. Hence the squared output radius on the positive input circle is a nonconstant quadratic trigonometric polynomial, attaining a specified value at finitely many points. For incoming $G$ and outgoing $F$ exchange the two pairs and reverse their coordinate orders. The rotation signs may reverse, which leaves this argument unchanged. A zero input radius in the last case forces zero output.

### Isometry excludes asymptotic approach

Let $S$ be the finite set of actual accumulation points of the projected boundary states. Distance to $S$ tends to zero by compactness, using the inherited energy metric. Choose nearest points at consecutive boundaries. Eventually the block sends the first nearest point exactly to the next one. Indeed their mismatch tends to zero and belongs to the finite set of distances $\|Ts-s'\|$ with $T\in\{F,F^2,G,G^2\}$ and $s,s'\in S$. By isometry the distances to $S$ are then constant, hence zero. Both scores are exactly $L$ from that boundary onward, contradicting infinitely many increases.

This proves finiteness of strict overtakes, with no numerical bound claimed. Fixed tie priority precludes infinitely many switches thereafter because each return to the nonpreferred site would require a strict overtake. The terminal orbit has period dividing three in double turns.

## Two controls on the same pair

Set $e=0$. For a strict transient, start at $(4\sqrt3,1,7,\sqrt3)$. The selected word begins $GFFGGFFF$ with three strict changes of leader. Its last three steps return to their starting state with strict upper priority throughout.

For a cycle, start at $(-\sqrt3/2,1/2,1/2,\sqrt3/2)$. On ties take $F$ when $ad<0$ and $G$ otherwise. The six successive choices are $F,G,F,F,G,G$. Both scores equal one before moves 1, 2, 3 and 5. Before moves 4 and 6 the inactive score is $13/16$ and the active score is one. The sixth move restores the state. The tie convention uses extra signed information. The two displacements alone allow a different future. The [exact control](greedy.py) works in frame expansion coefficients and evaluates the actual Gram norm of the differences.

## Refinement from one fixed edge

For general arities $q_0<m<l$ use $P=1-\cos\alpha$, $Q=1-\cos\beta$, $\rho=1-1/q_0$ as in the paired reduction. On the [fixed upper edge](../transport/CLOCK.md) after $n$ consecutive upper double turns the two **unscaled** squared changes are
$$
 2AP,\qquad 2AQ\rho^2\sin^2(n\alpha).
$$
The common fixed residual drops out.

**One handoff at most, with an exact criterion.** Let $R=\rho^2Q/P$. If $R<1$ the upper star stays strictly ahead. If the lower site ever acts after $n$ upper moves, put $b=-\sqrt A\sin(n\alpha)$ for the upper second pairing at that instant. The lower pairings are $(\rho b,0)$. After $k$ lower moves the upper first pairing stays $\sqrt A\cos(n\alpha)$ and its second becomes
$$
 b\big(1-\rho^2+\rho^2\cos(k\beta)\big).
$$
Hence the upper score never exceeds its value at handoff. It drops strictly for $k>0$ unless $\cos(k\beta)=1$, while the lower score is unchanged.

For completeness, whenever $R\ge1$ both angles are irrational multiples of $\pi$. Indeed a rational multiple with rational cosine would have $2\cos$ a rational algebraic integer by the root of unity identity. In the open interval $(0,\pi)$ this leaves cosines $0,\pm1/2$. Of these, $1-8u(1-u)$ with rational $0<u<1/2$ allows only $-1/2$ at $u=1/4$. For an arity pair $(j,h)$ this requires $(4-j)h=3j$, giving $(2,3)$ or $(3,9)$. Upper resonance gives $P=3/2$ and $\rho^2\le4/9$ with $Q\le2$. Lower resonance requires the triple $(2,3,9)$. Both imply $R<1$.

Thus $R=1$ never ties. When $R>1$ the sequence $n\alpha$ is dense modulo $\pi$, forcing a finite handoff even if ties favor the upper site. Density follows by pigeonholing multiples into arbitrarily small intervals, then iterating their nonzero difference around the circle. After **any** handoff every later choice is strictly lower. This classification is specific to the fixed upper edge. Its signed return freezes at $1-A+A\cos(n\alpha)$ after handoff since the lower turn fixes the probe.

## Different cofinal views at equal accumulated displacement

Take $m=q_0+1$ and $l=m+h$ with fixed integer $h\ge1$. Then $\mu=1/q_0^2$, $\nu=h/((q_0+1)(q_0+h))$, $R\to h$ and $q_0\alpha\to4$. For $h=1$ one has $R<1$ at every stage since $\nu<\mu$. For $h\ge2$ the first crossing of $R\sin^2(n\alpha)=1$ in the continuous phase occurs at $\arcsin(1/\sqrt R)$. Eventually the actual handoff lies within one step above or at that phase, regardless of ties. Thus $n\alpha\to s_h=\arcsin(1/\sqrt h)$ and $n/q_0\to s_h/4$.

Measure elapsed length by summing the actual full-state displacements and sample at the last completed move at or before a fixed length $s\ge0$. The upper step length $\sqrt{2AP}$ is asymptotic to $\alpha$. After handoff the lower step length is constant and its ratio to the upper length is $\sqrt R|\sin(n\alpha)|\to1$. Therefore the signed return of the **same fixed input and probe** tends to
$$
\begin{cases}
\cos s & h=1,\\
\cos(\min\{s,s_h\}) & h\ge2.
\end{cases}
$$
In particular for $h=2$ the return freezes at phase $\pi/4$ while the full state continues moving. At length $\pi/2$ the two limits differ by $1/\sqrt2$. This rules out a refinement-independent reading for this controller with this clock across these views. Each experiment fixes its arities throughout the run. The comparison does not address an execution changing its view during the run, or imply stabilization of a detector outcome.
