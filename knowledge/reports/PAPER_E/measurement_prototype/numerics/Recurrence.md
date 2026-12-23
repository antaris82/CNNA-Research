# Fixed finite gain forces empty blocks

This is a mathematical proof for the rotating preparation and the original feedback H10–H11. The finite chord certificates below are external integer calculations. The argument does not assume that a fractional offset stays fixed after its first appearance.

## Statement

Let the initial port be \(q_*=(1,-1)\), the tapes empty, the price \(P>0\), and the shared normalized gain \(1\le g=KP<\infty\). Use the two nonnegative contact shares and the silent ticks of H4. Use a fresh ready element per tick and the protected roll on older elements. There is no self-recontact. A completion is a fresh element with lamp weight exactly one. Index by source block, correcting the propagation delays separately in each arm. Assume sufficient supplies through each endpoint under discussion.

For an explicit \(B=B(g)\) below, put \(a=1/(2g)\) and \(H=\lceil4/a\rceil\). **Every interval of \(BH\) consecutive blocks after block zero contains a block with no completion in either arm.** Moreover, among any \(L\) blocks after startup the number of empty blocks is at least
\[
  \tfrac a2\lfloor L/B\rfloor-2.
\]
These bounds apply to every sufficiently long finite prefix with the same gain. They do not construct an inexhaustible source. For the common sequence of such prefixes they imply lower asymptotic density at least \(a/(2B)\). They give no asymptotic percentage independent of gain and no required double completion.

## Proof

**Residual gap.** Write \(W=Y/P\) for cumulative input, \(M\) for lamp mass and \(r=W-M\) in one arm. At a tick let \(d\in[0,1]\) be the increment, \(u=r+d-1\), \(z=\min(1,\max(0,gu))\). The actual mass increment equals \(z(2-z)\), hence
\[
 r'=u+(1-z)^2 .
\]
After block zero \(r=1/2\) in each arm. The interval \([a,1]\) is invariant. For \(u\le0\) the new residual is \(r+d\). For \(u\ge1/g\) it is \(u\in[1/g,1]\). Between these cases \(z(2-z)\ge z\ge u\), giving the upper bound. The lower bound follows from
\[
 r'=u+(1-gu)^2=\left(gu-1+\frac{1}{2g}\right)^2+
 \frac1g-\frac{1}{4g^2}\ge a.
\]
Silent ticks preserve the residual. Separate launch delays therefore leave the corrected calculation unchanged.

**A uniform angular net.** Write \(\phi=\arccos(3/4)\) and \(Z=e^{4i\phi}=(-31+3i\sqrt7)/32\). The phase ratio \(\phi/\pi\) is irrational as in the manuscript. Choose positive integers \(q,r_0\) such that both \(Z^q\) and \(Z^{-r_0}\) have positive imaginary part and chordal distance from 1 strictly below \(a\sqrt7/4\). Such powers exist by density of irrational rotation in both directions. Set \(D=q+r_0\) and \(B=2D\).

The points \(Z^j\), \(0\le j<D\), have covering radius less than \(a\sqrt7/4\) in chordal distance. Indeed, start at index 0 and repeatedly add \(q\) modulo \(D\) until returning to 0. Each step is one of the two short positive rotations. Their positive angles sum to a positive multiple of \(2\pi\). Every direction occurs on a traversed arc, within its chord length of the initial endpoint. Coprimality is unnecessary.

**Unavoidable fractional output.** At the endpoint after \(n\) blocks, for either arm the manuscript gives
\[
 W(n)=\frac n2\ \pm\frac{\cos((2n-1)\phi)-\cos\phi}{\sqrt7}.
\]
Decompose \(M(n)=C(n)+S(n)\), where \(C\) counts completions and \(S\) sums the positive strictly partial weights. Both are nondecreasing. Fix \(n\ge1\). Among endpoints \(n+1,\ldots,n+B\) each parity samples a rotated copy of the preceding net. At fixed parity the continuous range of the right-hand side modulo one is an interval of length \(2/\sqrt7>1/2\). The opposite parity shifts it by \(1/2\), covering the whole circle together. Choose a parity and angle attaining \(S(n)+a/2\) modulo one. Replacing the angle by a sample changes the cosine by less than \(a\sqrt7/4\). For some \(j\in[n+1,n+B]\) we have
\[
 \{W(j)-S(n)\}\in(a/4,3a/4).
\]
If \(S(j)-S(n)\le a/4\), then \(r(j)=W(j)-S(j)-C(j)\) has fractional part in \((0,a)\). This contradicts \(a\le r(j)\le1\), including the exact tie at 1. Thus \(S(n+B)-S(n)>a/4\) in each arm, possibly witnessed at different endpoints.

**Counting.** In any \(L\) consecutive blocks after startup, the total input is \(L\), the initial residual sum is at most 2, and the final one is at least \(2a\). The combined partial increase is at least \((a/2)\lfloor L/B\rfloor\) by disjoint windows. The number of completions is at most \(L+2-2a-(a/2)\lfloor L/B\rfloor\). Each nonempty block costs at least one completion. At \(L=BH\) fewer than \(L\) completions occur. This proves both claims.

## Effective examples

Run `python3 net_bound.py`. The two powers are enclosed by exponentiation by squaring with outward-rounded dyadic intervals. The chord test uses \(|Z^k-1|^2=2(1-\Re Z^k)\).

| Normalized gain | \(q\) | \(r_0\) | \(B\) | \(H\) | \(BH\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 37 | 13 | 100 | 16 | 1,600 |
| 50 | 376 | 3,171 | 7,094 | 400 | 2,837,600 |
| 200 | 376 | 4,675 | 10,102 | 1,600 | 16,163,200 |
| \(280P\) | 5,051 | 50,134 | 110,370 | 6,635 | 732,304,950 |
| \(1995P\) | 497,417 | 70,338 | 1,135,510 | 47,273 | 53,678,964,230 |
| \(20000P\) | 1,130,459 | 70,338 | 2,401,594 | 473,907 | 1,138,132,207,758 |

Here \(P=3033/1024\) in the last three rows. These are conservative interval lengths. The argument uses no statistical independence, limiting decimal simulation or laboratory click identification.
