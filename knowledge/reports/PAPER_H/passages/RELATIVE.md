# Can the current response itself determine when to change the view?

This is a proposed discrete law at one marked site, with an analytical limit. It does not assume an even clock, a repetition count, a duration, or a target angle. It does assume a stopping criterion, a marked input and increasing successor views. It retains the incoming signed return as memory until the width changes. Evaluating that number is an ideal mathematical read, with no physical detector included.

## An all-step test

Prepare the actual edge unit $e$, admitted from width $q$ onward, and use $W_p=W(u;p,p+1)$. At entry to width $p$ let $y$ be the carried state and $r=\langle e,y\rangle$. Keep executing $W_p$ until the first **positive integer** $t$ with
$$
r_t^2\le(1-T_p)r^2,\qquad r_t=\langle e,W_p^t y\rangle .
$$
Then carry the entire state $W_p^t y$ into the next width. If no crossing occurs, the layer does not finish. Use either of the two dimensionless fractions from [REPEATS](REPEATS.md),
$$
T_p=1-\rho_p^2\quad(c=2),\qquad
T_p=4\rho_p^3/p\quad(c=4),\qquad \rho_p=1-1/p .
$$
In both cases $T_p=c/p+O(p^{-2})$. The first is also the actual residual $\|(I-D)y\|^2$ by [sector containment](ROWBUDGET.md) for all incoming states in this history. The second refers to the original edge. Here the budget is a **fraction of the current squared return**. In [FEEDBACK](FEEDBACK.md) it is an absolute amount. A finite comparison uses rational values by [the exact recurrence](REPEATS.md). This rule may keep testing forever in the absence of a crossing. No totality claim is needed outside the range proved below.

## A sign change selects the later parity

Fix any finite $L>1$. For sufficiently large $q$, every layer $q\le p<Lq$ finishes. The following large-width conclusion concerns bounded ratios only. The initial layer takes **one** turn. All subsequent layers $q<p<Lq$ take an **even** number of turns, with
$$
t_p=\tfrac12\sqrt{cp}+O_L(1),\qquad
r(M)=-(M/q)^{-c/2}+O_L(q^{-1/2}),\qquad q<M\le Lq .
$$
Here $r(M)$ is the signed return at entry to width $M$. The minus sign records one initial reversal. In particular the power-law envelope is obtained without inserting a two-turn sampling rule.

To prove this, the first turn from $e$ gives $1-2\rho_q^2=-1+4/q+O(q^{-2})$. Its squared return drops by $8/q+O(q^{-2})$, sufficient for either fraction for large $q$. Now suppose $r=-a$ with $1\ge a\ge\delta>0$. Put
$$
B=2/(p+1),\quad h=(p^2-1)^{-1/2},\quad \epsilon=2\arcsin(1/p),\quad
v(t)=(a+B)\cos(t\epsilon)-(1+a)h\sin(t\epsilon).
$$
The exact update is $r_t=B-(-1)^t v(t)$. For $t=O(\sqrt p)$,
$$
v(t)=a+B-2at^2/p^2+O(p^{-3/2}).
$$
At odd steps the return is positive. At even steps it is negative throughout this range for large $p$. On even steps its squared decrease is $4a^2t^2/p^2+O(p^{-3/2})$. Bracketing the first crossing by fixed offsets on either side of $\sqrt{cp}/2$ gives the stated estimate for the first even candidate $t_*$. Indeed increasing either offset by a fixed amount changes the leading loss by a constant times $a^2 p^{-3/2}$, dominating the uniform remainder for sufficiently large offsets depending on $\delta$. For every earlier odd $t$,
$$
r_t=B+v(t)\ \ge\ a\sqrt{1-T_p}+2B-O_\delta(p^{-3/2})>a\sqrt{1-T_p}.
$$
Thus the odd candidate always misses, including immediately before $t_*$. The selected return remains negative and
$$
|r_{t_*}|/a=1-c/(2p)+O_\delta(p^{-3/2}).
$$
Take $\delta=L^{-c/2}/3$. Summing logarithms through any prefix on which the lower bound holds gives $|r(M)|=(M/q)^{-c/2}+O_L(q^{-1/2})$. This includes the first output that could violate the lower bound, a contradiction for large $q$. This proves the claimed finite-ratio result. It does not exchange the limits $q\to\infty$ and $L\to\infty$.

## What becomes continuous?

The envelope $R(L)=L^{-c/2}$ composes by multiplication of width ratios. With $s=\log L$ it obeys $dR/ds=-(c/2)R$. The ratio and logarithm describe the limiting outputs after execution. They are never used by the discrete trigger. At $M/q=2$ the two rules give limiting squared returns $1/4$ and $1/16$, on the same initial edge, with identical total energy. Both are insensitive to the choice among admitted initial labels. At finite width the rule depends on the state, so linearity on other preparations has not been shown.

There are two further distinctions. Fresh initialization pays a sign reversal, so signed factors from independently restarted experiments do not obey the envelope composition law. With the sign carried along, the later **ratios** do. Also, for this chosen history the fixed-edge decay is weak in the full carrier. Indeed apply [DIAGONAL](DIAGONAL.md) to the words that actually ran on $e$. All other fixed entries vanish, the surviving amplitude has modulus below one for $L>1$, and the full norm stays one. Neither a unitary physical time group nor a definite measurement event follows. A rule for interleaving two active neighbors must justify its own updates because the other site can change the input to the trigger.

At initial width 3, the exact counts through width 5 are 1, 5 and 7 for either rule. This small example does not have the eventual parity pattern. [Finite tests](relative.py) check every single step, including odd candidates. They also test the signed sine term against the rational recurrence and small radial projections. The limits and the range of the parity selection are analytical.
