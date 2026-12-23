# The onset of full releases for the rotating H11 train

The conclusions concern the original H11 without recontact, with initially empty tapes, corrected delays and supply through each observed prefix. The gain is normalized by \(g=KP\). The proof combines mathematical bounds with finite exhaustive integer enclosures. These files are external to the Lean kernel.

Run the two scripts separately with Python 3 and the standard library.

```sh
python3 band.py
python3 chord_integer.py
```

The first script certifies two startup gain intervals, 184 terminal rectangles and a strictly saturated B contact at block 60,606,448,852,625. The second verifies all six oriented chord certificates from the empty-block argument independently in \(\mathbb Z[i\sqrt7]\). It raises \(-31\pm3i\sqrt7\) to the indicated positive integer powers and compares against the exact denominator \(32^k\). In particular, both large-gain entries \(1995P\) and \(20000P\) pass.

## Statement and scope

Put \(g_-=1368916732215/10^{12}\) and \(g_+=1368916732216/10^{12}\).

- For every \(0\le g\le g_-\), neither arm has a full release in any finite train.
- At \(g=g_+\), each arm has a positive lower density of full releases along the consistent finite prefixes. There is also an explicit strict witness in B.
- The infimum of gains allowing a full release lies in \([g_-,g_+)\). Continuity at the witness implies the strict inequality on the right. Every finite composition of the clipped H11 updates is continuous in gain.
- No monotonicity of the actual sequence in gain is assumed. The calculation does not locate a first contact, prove onset at the infimum, or classify all higher gains.

## Reproducing the certificate

**Residual map.** Let \(r=W-M\), let \(d\) be an increment in units of price, and write \(u=r+d-1\). If \(u\le0\) the new residual is \(1+u\). Otherwise it is \(F_g(u)=u+(1-gu)_+^2\). A full release occurs precisely at \(gu\ge1\). Earlier work covers \(0\le g<337/256\) by the per-contact dose bound. In the remaining range \([337/256,g_+]\) the standard invariant is \(0\le r\le1\). The early dose \(81w/337\) cannot make a full release because \(u\le d\). Zero-dose ticks preserve the residual. Each arm ends the first block at \(r=1/2\). Thereafter \(1/2\le r\le1\), because for positive excess the minimum \((4g-1)/(4g^2)\) exceeds \(1/2\) throughout this gain interval.

**Rotation.** Put \(\phi=\arccos(3/4)\), \(p=2k\phi\pm\pi/2\) with the plus sign for A, and \(t=\tan(p/2)\). For \(j\ge0\),
\[
 w_i(k-j)=\tfrac12[1+\cos(p-2j\phi)].
\]
The target \(w_i(k)=1/(1+t^2)\). A phase with \(|t|>1/4\), including the missing chart point \(p=\pi\), has \(gu\le g_+(256/337)(16/17)<1\). Only \([-1/4,1/4]\) needs verification.

**Endpoint enclosure.** The function `basis` generates integers \((a_j,b_j,d_j)\) representing
\((a_j+i\sqrt7 b_j)/d_j=e^{2ij\phi}\)
by multiplying by \((1+3i\sqrt7)/8\). For endpoints of each interval in \(t\) the coordinates \(\cos p=(1-t^2)/(1+t^2)\), \(\sin p=2t/(1+t^2)\) are rational. Each endpoint evaluation uses \(D=2^{128}\), scaled integer endpoints, and the adjacent integers at \(D\sqrt7\) obtained by integer square root. As a function of \(t\), the second derivative of the weight is
\[
 \frac{-2\cos(p-2j\phi)+2t\sin(p-2j\phi)}{(1+t^2)^2}.
\]
Its absolute value is at most four. The linear interpolation error over width \(h\) is therefore at most \(4h^2/8\). The code enlarges the endpoint range by this amount with outward rounding. This treats the same phase across the 121 weights. Losing correlations between their enclosing intervals is conservative.

**Propagation.** All bounds are closed. Scaling by the rational shares uses floor on the left and ceiling on the right. On the nonnegative excess domain the response decreases weakly with gain. Its convex dependence on \(u\) has the unique minimum at \(u_*=(2g-1)/(2g^2)\). The minimum over an input box uses the upper gain and \(u_*\) clipped to the excess interval. The maximum uses the lower gain and the two excess endpoints. A negative interval part is propagated separately. No distinction between numerical near-equality and exact saturation is made.

**Startup and infinite tail.** The startup routine advances both arms from zero through block 120. It covers \([337/256,g_-]\) by two closed gain intervals. For every \(k>120\), the tail routine starts before block \(k-120\) with the whole invariant interval \([1/2,1]\). It advances 120 full blocks and the target early contact. The geometric bound on \(w_i(k)\) or an upper enclosure of \(gu\) strictly below one must close each rectangle. Otherwise the rectangle is bisected with overlapping endpoints. Failure to resolve a box stops the script. Since the bound holds for every possible preceding state, no convergence or loss of memory is assumed.

**Strict witness.** At \(g_+\), let \(T=\lfloor-19972297912236 D/10^{14}\rfloor\), \(b=\lfloor2D/10^{15}\rfloor\). The same history calculation gives \(gu>1+10^{-14}\) throughout \([(T-b)/D,(T+b)/D]\). This interval has positive length. The orbit in each arm is an irrational rotation, so the corresponding open arc has positive visit frequency. Alternatively, compactness and density give a uniform bound on the waiting time. An explicit B witness follows by repeated squaring of \(e^{2i\phi}\) with outward complex interval operations at block \(k=60606448852625\). The script checks
\[
 (T-b)/D < -\cos(2k\phi)/(1+\sin(2k\phi)) < (T+b)/D
\]
with a positive denominator. The witness concerns the specified model and a correspondingly long supplied prefix. No run of that many laboratory trials is assumed.
