# Two ways to read the slow mode and one ambiguity

[TwoScaleDraft.lean](TwoScaleDraft.lean) · [OrderBlindDraft.lean](OrderBlindDraft.lean) · [Exact two-plane spectrum](JOINT.md)

The [adjacent experiment](CHAIN.md) uses repeated upper and lower double turns at one fixed pair of stars for each refinement stage. In this note a sample is taken after a whole pair. The sign of the edge coordinate is retained. The value at the start is known to be one. No intermediate detector interaction is modeled.

## Calibration and separation

After the first four returns form $M_1,\ldots,M_4$ as in JOINT. With gaps $s_\pm=1-\cos\theta_\pm$ put $B=s_++s_-$, $C=s_+s_-$. The nonzero determinant $D=M_1 M_3-M_2^2$ yields
$$
B=(M_1 M_4-M_2 M_3)/D,\qquad
C=(M_2 M_4-M_3^2)/D,\qquad
A=(B M_1-M_2)/C .
$$
For $b_n=a_n-(1-A)$ let $c_\pm=\cos\theta_\pm$. Remove the fast component with just three consecutive signed samples after calibration,
$$
\frac{b_{n+2}-2 c_+ b_{n+1}+b_n}{2(c_--c_+)}
=A(1-\eta)\cos((n+1)\theta_-).
$$
Swapping the signs isolates the fast component. `TwoScale.determinant` and `unique` prove the conditional scalar determinant identity and uniqueness of the two recurrence coefficients. `isolate` and `separate` prove the cancellation and uniqueness for two sequences satisfying distinct second-order recurrences, stated without division. The spectral derivation of those inputs in JOINT remains analytical. For consecutive arities the denominator here is asymptotic to $32/q^2$. The operation can substantially amplify read errors even before accounting for calibration errors.

## A window derived from the faster oscillation

For $m=q+1$, $l=q+2$, let $N$ be the nearest positive integer to $2\pi/\theta_+$ with a fixed tie convention. This length follows from the fast period once the decision to average over one period has been made. On any window of $N$ consecutive samples starting at $n$, the fast exponential has mean of magnitude
$$
\frac{|\sin(N\theta_+/2)|}{N\sin(\theta_+/2)}
\le \frac{\theta_+}{4N\sin(\theta_+/2)}
=O(q^{-1}).
$$
This is the finite geometric sum and $|N\theta_+-2\pi|\le\theta_+/2$. The slow cosine varies from its initial value by at most $(N-1)\theta_-=O(q^{-1/2})$. These estimates are uniform in $n$. Thus for $n\theta_-\to s$,
$$
\frac{1}{N}\sum_{j=0}^{N-1}a_{n+j}\ \longrightarrow\ \tfrac12\cos s.
$$
This is a limit of signed averages. Averaging the squared reading instead retains a contribution from the square of the fast term. The response has two resolvable rates on the same recorded history. Choosing to filter the record supplies an observation rule. Neither a time unit nor a chronological execution law follows from the filter.

## Equal clocks can hide different orders

Let $F=W_0^2$, $G=W_1^2$ and $x=e_{u,i}$. Since $Gx=x$,
$$
G(FG)^n x=(GF)^n x,\qquad
\langle (FG)^n x,x\rangle=\langle (GF)^n x,x\rangle .
$$
`OrderBlind.paired_orders` proves this for the actual turns on one comparison pin at every count. Even complete knowledge of this scalar history cannot distinguish the two orders. The algebra uses only $Gx=x$ and pairing preservation for $G$.

The states need not agree. After one cycle the $G$-active part of $Fx$ has squared norm $A\sin^2\alpha\,\rho_q^2$ by the four-direction reduction in JOINT. Hence
$$
\|GFx-FGx\|^2=2(1-\cos\beta)A\sin^2\alpha\,\rho_q^2 .
$$
At $2,3,9$ this is $3/16$. This magnitude is an analytical consequence of the reduction. The [rational check](joint_clock.py) tests the moment inversion and prediction. The [window check](window.py) tests the two filtering formulas numerically. A return value alone cannot be treated as a full state, and the record here specifies no exclusive outcome.
