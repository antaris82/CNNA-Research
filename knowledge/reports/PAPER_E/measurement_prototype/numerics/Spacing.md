# Audit of the time estimates in §§8.18–8.19

These arguments use ordinary real analysis outside Lean. [PadRun.one_run](../pad8/PadRun.lean) independently establishes the existence of sufficient finite spacing. Nothing here changes the detector transition, supplies a physical duration per step, or identifies a full projection with a macroscopic click.

## Reading times and the meaning of the minimum

Fix the ideal input, normalization T = 1, finite gain $g=KP\ge1$ and $\kappa>1$. Let $D_*(N)$ be the smallest number of silent samples after **each** early and late contact for which the following are true at the end of **every** such interval on both arms through block $N-1$.

1. All started elements have unit output and the remaining elements are ready.
2. The count equals the prescribed cumulative floor.

The reserve covers every step. Each arm uses its own propagation correction. The definition does not merely require the correct total at the last time. Settling times are measured from admission of a sample. An input may saturate immediately. The corresponding H13 service rule still inserts a final tick.

If the preceding reading was correct and settled, the old output mass is its integer count $j$. For a fresh input set $v=W_{\rm new}-j-1$. There is no start for $v\le0$. A positive excess is below one and the initial output weight is $\ell_0=z(2-z)$ with $z=\min(1,gv)$. Thus $v\le\ell_0\le 2gv$. There is no second start during silence. Settled older elements retain their weight at every step. The new element has the same response for every preceding history of that settled mass. Consequently $D_*(N)$ equals the maximum number of extra ticks to first unit output under these settled starting conditions. This maximum is sufficient by induction. A smaller value fails no later than its first missed completion. The maximum H13 wait is the same up to the single mandatory tick for immediate saturation.

## Finite error bound at 6,000 blocks

At each nonzero ideal contact of a given arm the distance of the cumulative input to the nearest integer is at least $\delta=11117391/10^{12}$. The first two zero rows require separate treatment. The test [finite_margin.py](finite_margin.py) computes $e^{2ik\phi}=(c_k+i\sqrt7\,s_k)/8^k$ by integer multiplication, encloses the root by consecutive dyadic points and adds the early and late contributions with downward and upward rounding. The calculation is repeated at 96 and 192 binary places. It checks every threshold bracket, independently of any detector simulation. The reported generic gap 19 uses only $\ell_0\ge v$ and $\ell'\ge\kappa\ell$ before saturation. A sharper estimate uses the specified gain.

Take $g=\kappa=2$ and $\epsilon=5\cdot10^{-7}$. Assume the **entire cumulative** input trace in each arm is within $\epsilon$ of the nominal one at every update. The detector starts empty, the supplies and gains are unchanged, and there is no perturbation of the stored state. During initial silence the input is below threshold. At a later nominally inactive contact or its silence the old settled count and the strict margin prevent a start. At a nominal start the actual excess $v$ lies in $[\delta-\epsilon,1-\delta+\epsilon]$. Since $z\ge v$ and the function $z(2-z)$ is increasing on $[0,1]$,

$$
\ell_0-v \ \ge\ v(1-v) \ \ge\ (\delta-\epsilon)/2\ > 2\epsilon .
$$

During the following silence the input can rise by at most $2\epsilon$ relative to admission. The response weight cannot decrease, so a second start is excluded. The map $F(x)=1-(1-x)\max(0,1-2x)^2$ is increasing on the relevant interval. Applying it with downward rounding from the worst-case initial weight gives the following lower bounds in units of $10^{-12}$.

~~~text
step        0          1           2           3            4             5             6              7
bound 42469113  212331136  1061295042  5297469214  26263435284  125871494869  510585455771  1000000000000
~~~

Step six has already crossed one half. Step seven is exactly full, which closes the induction. [padding_check.py](padding_check.py) separately checks the actual ideal schedule at every spacing from zero to eight. All smaller spacings fail, so seven is minimal for this specification at this horizon. The error bound is sufficient, with no claim of optimality. It is not a bound for uncorrelated noise of the stated magnitude in every packet.

## Long waits

Let $h=0$ on no start and otherwise let $h$ be the earliest H13 wait. For $m\ge1$, the test $h>m$ is equivalent to a positive start with $\ell_m<1$. Put $\lambda=1+2\kappa$. For $0\le j<m$ on this event,

$$
\ell_{j+1}=\lambda\ell_j-\kappa(\kappa+2)\ell_j^2+\kappa^2\ell_j^3,\qquad
\kappa\ell_j\le\ell_{j+1}\le\lambda\ell_j .
$$

The upper ratio satisfies $\lambda\ell_j/\ell_{j+1}\le1+(\kappa+2)\ell_j$. The sum of the preceding weights is bounded by the geometric series $1/(\kappa-1)$. Multiplying and taking logarithms proves

$$
0<v<\lambda^{-m}/(2g)\ \Longrightarrow\ h>m\
\Longrightarrow\ 0<v<\exp((\kappa+2)/(\kappa-1))\lambda^{-m}.
$$

Apply these inequalities on each parity separately. Write $p=k\bmod2$, $t=(2k-1)\phi$, $\sigma=1$ for A and $-1$ for B, and $f=81/337$ or 1. Subtracting $\lfloor k/2\rfloor$ from the cumulative input gives

$$
C(t)=\frac{p+f}{2}-\frac{3\sigma}{4\sqrt7}
+\sigma\left[\left(\frac1{\sqrt7}-\frac{f\sqrt7}{8}\right)\cos t
-\frac{3f}{8}\sin t\right].
$$

The squared amplitude is $1/7-f(1-f)/4$. Every crossing of an integer has nonzero derivative. Indeed, the squared distance of the centre to an integer is irrational unless $p=f=1$ and the integer is 1. In that case the distance squared is $9/112$, strictly below $1/7$. Upper bounds on the sum of small arc lengths follow by the mean value theorem. For the lower bound the early crossing in [Settled.md](Settled.md) has positive increment in each arm. For a late crossing use $p=1$ and $t=-\phi$. The two cumulative inputs reach integers with last increment $(1-81/337)/2$. On a sufficiently short one-sided arc the previous count is the integer just below the crossing. Thus the small positive fractional part really is the excess, not merely a necessary test.

For each fixed $m$ the threshold sets are finite unions of arcs and endpoints. The rotation argument of §7.1 proves the limiting fraction of contacts with $h>m$ lies between positive constants times $\lambda^{-m}$ for large $m$. This statement is about service under the earliest H13 rule. It does not estimate the error rate of an H12 trajectory that has already missed an earlier deadline.

## Extremes over a finite horizon

The following extra ingredient is external to the proof assistant. [Ouaknine and Worrell, Effective Positivity Problems for Simple Linear Recurrence Sequences, Corollary 6, p. 11](https://www.cs.ox.ac.uk/james.worrell/simple-eff.pdf#page=11) implies that for fixed algebraic unit complex numbers $\xi,\zeta$ there is $C>0$ with $|\xi^j-\zeta|\ge j^{-C}$ whenever $j\ge2$ and $\xi^j\ne\zeta$. This uses the Baker–Wüstholz bound. No numerical value of $C$ is needed.

* On either parity the unit complex phase is a fixed algebraic factor times $\xi^j$ with $\xi=e^{4i\phi}=(-31+3i\sqrt7)/32$. The finitely many integer crossings above give algebraic points since multiplication by $e^{it}$ reduces each crossing equation to a quadratic with algebraic coefficients. Divide by the initial factor. No actual contact is integral by §4. Nonzero slopes at all crossings, compactness elsewhere and the finitely many initial cases give $v\ge c N^{-C}$ for positive starts through block $N-1$, with constants uniform over the four contact types. The completion estimate therefore gives $D_*(N)=O(\log N)$.
* For the converse fix a small arc of length $\delta$ on the increasing-excess side of an early crossing, with $0<v\le c'\delta$. Pigeonholing the first $O(1/\delta)$ multiples of the phase gives a nonzero step of angular magnitude $s<\delta/2$, of either sign. Applying the same separation result with $\zeta=1$ bounds $s$ below by a positive constant times $\delta^{C'}$. At most $1+\lceil 2\pi/s\rceil$ multiples of this step suffice to hit the arc from the initial phase. The original index is thus $O(\delta^{-(1+C')})$. Take $\delta=N^{-b}$ with $0<b<1/(1+C')$. For all sufficiently large $N$ such a start occurs inside the train. Its weight after $D$ silent ticks is at most $2gc'\delta\lambda^D$. Reaching one requires a positive multiple of $\log N$ ticks asymptotically.

This proves logarithmic order for the least common spacing, at fixed gains, for the ideal prepared train. The constants are not practical estimates. This result says nothing about a clock duration measured in seconds or about a source that adjusts its own cadence.
