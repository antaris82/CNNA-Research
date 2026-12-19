# A stopping test on the evolving preparation

This analytical experiment retains the starting edge as a mark. It uses successive full-star layers at **one** site, with no reset. Unlike [fixed-reference calibration](REPEATS.md), each layer now decides how many times to act using the return of the actual carried state.

Let $e$ be the initial edge unit at that site, admitted from width $q$ onward, $y$ the state at entry to layer $(p,p+1)$, $r=\langle e,y\rangle$ and $r_t=\langle e,W^t y\rangle$. Take the first positive even $t$ satisfying
$$
r^2-r_t^2\ge T_p.
$$
If no such count exists, stop advancing the width. The two thresholds to test are
$$
T_p=1-\rho_p^2\quad\text{or}\quad T_p=4\rho_p^3/p,\qquad \rho_p=1-1/p.
$$
The first is exactly $\|(I-D)y\|^2$ since $y-e$ is in the current base sector. The second uses the sibling energy of a single turn of the marked unit, as in REPEATS. The rule compares the decrease of a **single squared edge reading** with this absolute budget. Total energy remains one. This is a proposed trigger, not a law deduced from Ω.

## Existence of a first crossing

Write $A=(p-1)/(p+1)$, $B=1-A$, $\epsilon=2\arcsin(1/p)$, $\alpha=2\epsilon$. The exact [block recurrence](REPEATS.md) gives
$$
r_{2n}=B+z_n,\qquad
z_n=(A+r-1)\cos(n\alpha)+\frac{1-r}{\sqrt{p^2-1}}\sin(n\alpha).
$$
All $r$ in this experiment are rational. Put $D_*=r^2-T_p$ and $H^2=(A+r-1)^2+(1-r)^2/(p^2-1)>0$. If $D_*<0$ no count qualifies. At $p=2$ test $n=1,2,3$ since $\alpha=2\pi/3$. Otherwise put $d=2\cos\alpha=2-16(p^2-1)/p^4=a/b$ in lowest terms with $b>1$. The rational recurrence $z_{n+2}=d z_{n+1}-z_n$ starts at $z_0=r-B$ and the rational $z_1$ from the two-turn formula.

For $p\ge3$, $2\cos(n\alpha)$ has reduced denominator $b^n$ for $n\ge1$. Indeed the numerator after multiplying by $b^n$ is congruent to $a^n$ modulo $b$, by the same recurrence with starts $2,d$. Thus no positive multiple has cosine one. Positive multiples of $\alpha$ are dense modulo $2\pi$. To see this, by pigeonholing successive multiples find a positive multiple within any tolerance of zero from either side. Its further positive multiples traverse the circle in steps of that magnitude.

Consequently, if $D_*>0$ and $B<H+\sqrt{D_*}$, some integer enters the strict target interval and enumeration finds the first weak crossing. If $B>H+\sqrt{D_*}$ none can. In the remaining cases the only possible target is $z_n=\sqrt{D_*}-B$. This includes the case $D_*=0$. All comparisons here are exact by sign checks and squaring nonnegative quantities.

For clarity, equality need not be decided by an unbounded negative search. Discard irrational targets since $z_n$ is rational. The rational pair $(z_n,z_{n+1})$ preserves the positive form
$$
G(x,y)=x^2+y^2-dxy.
$$
At a prescribed rational first entry there are at most two possible rational second entries, found by the quadratic formula and a rational square check. Let $g$ be the polar inner product of $G$, $v_0=(z_0,z_1)$ and $v$ a candidate pair. For an actual pair at index $n$ we have
$$
2g(v_0,v)/G(v_0)=2\cos(n\alpha).
$$
Both sides satisfy the same recurrence and agree at indices zero and one. The index-one identity follows by inserting $(z_1,dz_1-z_0)$. Thus the reduced denominator must be $b^n$. Only finitely many candidate indices remain to test directly. Take the least successful positive index. This finite decision is an analytical result. The sample script below only uses bounded witnesses.

## Why this feedback exhausts its own resource

After reaching width $M$,
$$
0\le r(M)^2\le1-\sum_{p=q}^{M-1}T_p.
$$
Both thresholds satisfy $T_p=c/p+O(p^{-2})$, with $c=2$ for the sector deficit and $c=4$ for the sibling energy. Hence **no execution satisfying either absolute loss condition can advance forever**, irrespective of how much longer it waits at each layer.

In fact the first width $M_q$ where advancement fails satisfies
$$
M_q/q\longrightarrow \exp(1/c).
$$
The budget gives the upper limit directly by the harmonic sum estimate. For the lower limit, while $r^2\ge\delta>0$ the exact formula yields, uniformly for even $t=O_\delta(\sqrt p)$,
$$
r_t=r-2rt^2/p^2+O_\delta(p^{-3/2}),\qquad
r^2-r_t^2=4r^2t^2/p^2+O_\delta(p^{-3/2}).
$$
The first admissible even count is $\sqrt{cp}/(2|r|)+O_\delta(1)$. Indeed fixed sufficiently large offsets on either side of this leading count dominate the uniform error in the loss, and the leading loss increases up to the lower bracket. Thus the loss at the chosen count is $c/p+O_\delta(p^{-3/2})$. Fix $1<L<\exp(1/c)$ and take $0<2\delta<1-c\log L$. Summing the error gives $O_\delta(q^{-1/2})$. Up to $M\le Lq$ it follows by induction that
$$
r(M)^2=1-c\log(M/q)+O_\delta(q^{-1/2})>\delta
$$
for large $q$. Every such layer can advance, proving the lower limit. This argument makes no uniform first-count estimate near depletion.

At a fixed site this separates the two notions of a stop. A fresh calibration can keep setting a block length while the recorded edge weakens. Demanding the full absolute loss from the evolving edge eventually fails. A rule that trades excitation between marked edges or changes the threshold with the retained energy requires its own test.

[Exact finite controls](feedback.py)
