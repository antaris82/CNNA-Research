# Independent numerical checks for Theorem 8

Run [check_lags.py](check_lags.py) from a shell with Python 3.9 or later and assertions enabled. It uses only the standard library. The two commands below have different second horizons.

~~~sh
python3 check_lags.py
python3 check_lags.py --large 100000
~~~

Every count starts with $B$ at block $k=1$ and pairs it with $A$ at block $k+\ell$. The initially silent block is excluded. For $M$ anchors all three lags use exactly the same denominator. The last required block is $M+2$.

| Anchors $M$ | Lag 0 | Lag 1 | Lag 2 | Lag 1 frequency | Lag 2 frequency |
|---:|---:|---:|---:|---:|---:|
| 2,047 | 0 | 474 | 939 | 0.23155838 | 0.45872008 |
| 100,000 | 0 | 23,206 | 45,812 | 0.23206000 | 0.45812000 |
| 4,000,000 | 0 | 928,239 | 1,832,403 | 0.23205975 | 0.45810075 |

## Independent paths

1. **Port arithmetic.** Start from $(1,-1)$. Apply $R$ with entries $-3/4,\pm\sqrt7/4$ to both amplitudes, retaining integer numerators in $\mathbb Z[\sqrt7]$ over $4^k$. Square each amplitude and add half its square to that arm's balance. Compare with one by exact signs, subtract each paid unit and check the new balance. Packet weights sum to one. The script verifies exactly one increment at each positive block through block 2,049. It does not impose complementary increments. This calculation alone gives 474 and 939.
2. **Arc arithmetic.** Independently generate the marks by the two phase cuts below. Compare every positive block through 2,049 against the first path, then use the cuts for the larger calculation. All required comparisons are checked by integer enclosures. An undecided comparison stops the program. The program regenerates the same mathematical protocol, without invoking Lean or sampling physical detector records.

Write $x=\phi/\pi$ and $y=\beta/\pi$. The program uses Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and the half-angle identities

$$
\phi=2\arctan\sqrt{1/7},\qquad
\beta=2\arctan\sqrt{(7-2\sqrt7)/(1+2\sqrt7)}.
$$

Integer square roots enclose the radicals. For each nonnegative argument below $3/5$, the first 200 terms of the alternating arctangent series give a lower sum, with the next term bounding the remainder. The program rounds every power and term outward at denominator $10^{62}$ and the final ratios at $10^{36}$. The resulting enclosures of the closed forms, widened to 24 decimal places, are

$$
\begin{aligned}
(1-x-y)/2&\in[0.232059378556173701649336,\ 0.232059378556173701649337],\\
(7x+y-1)/2&\in[0.458100989931673953992005,\ 0.458100989931673953992006].
\end{aligned}
$$

These enclose the analytic expressions. The finite counts check the coding and do not establish an infinite limit.

## Pointwise identities and the endpoints

Native pulse $i$ corresponds to block $i+1$. Write $H_i$ for the high cut, $L_i$ for the low cut and $A_i,B_i$ for the corresponding marks. In turns,

$$
H_i=\lfloor(i+1)x\rfloor-\lfloor ix\rfloor,
\qquad L_i=\mathbf1\{\operatorname{dist}((i+1/2)x,\mathbb Z+1/2)<y/2\}.
$$

In particular $H_0=0$. The finite check excludes equality at both $L$ boundaries. For even $i$, $A_i=L_i+H_{i+1}$. For odd $i$, $B_i=H_i+L_{i+1}$. In the second calculation the other mark is the complement. The script checks the two identities of `LagMasks.lag_one` and `LagCoding.lag_two` (file names, namespace `CNNA.PaperELagCoding`) at every even starting index used. Set $E_i=B_iA_{i+1}$ and $F_i=B_iA_{i+2}$. Then

$$
\begin{aligned}
 E_i+E_{i+1}&=1-L_i-H_{i+1},\\
 F_{i+1}+F_{i+4}&=\sum_{j=1}^7 H_{i+j}+L_{i+2}+L_{i+6}-L_{i+4}-1 .
\end{aligned}
$$

Write $P_r(M)$ for the lag-$r$ count. For $k=2N$ put $S_H=\sum_{j<N}H_{2j+1}$ and $S_L=\sum_{j<N}L_{2j}$. Summing the equations gives

$$
 P_1(k)=N-S_H-S_L,\qquad
 P_1(k)+P_2(k)=3\lfloor kx\rfloor+R_H+R_L+R_F,
$$

where

$$
\begin{aligned}
 R_H &=\sum_{j=1}^7\sum_{0\le r<j,\ r\equiv j\ (2)} (H_{k+r}-H_r),\\
 R_L &= L_k-L_0+L_{k+4}-L_4,\\
 R_F &= F_0+F_2-F_k-F_{k+2}.
\end{aligned}
$$

Indeed, the seven shifted high-cut sums leave three even and four odd sums plus their endpoints. One even and one odd sum telescope to $\lfloor kx\rfloor$. For $M=k+1$ add $E_k$ and $F_k$ to their respective counts. The endpoint formulas remove any convention about missing trials at the end of a record. Extra endpoint values used in the check do not change the anchor set.

## Finite discrepancy test

Each of $S_H,S_L$ is a count in an interval $[1-z,1)$ along $t_j=\{t_0+2jx\}$. The respective pairs $(t_0,z)$ are $(x,x)$ and $((1+x-y)/2,y)$. For any positive integer $m$ set $d=\{2mx\}$. The sawtooth identity

$$
 \mathbf1_{[1-d,1)}(t_j)=d+t_j-t_{j+m}
$$

leaves just the first and last $m$ terms after summation. The count for $d$ differs from $Nd$ by strictly less than $m$. If $d<z$ this gives a lower bound for the count for $z$. If $z<d$ it gives an upper bound. The script minimizes the outward bound on $N|d-z|+m$ separately on each side among certified comparisons. Once $m$ reaches the larger incumbent bound no larger offset can improve it. Trivial bounds of zero and $N$ are retained as fallbacks. Exact endpoints above then give the following bounds without treating the two lags as independent.

| $M$ | Offsets below/above for $H$ | Offsets below/above for $L$ | Lag 1 count interval | Lag 2 count interval |
|---:|---:|---:|---:|---:|
| 2,047 | 7, 44 | 5, 55 | [362, 501] | [912, 1051] |
| 100,000 | 57, 107 | 5, 55 | [22973, 23730] | [45288, 46045] |
| 4,000,000 | 2150, 2526 | 4730, 55 | [925538, 935766] | [1824876, 1835104] |

The bounds are deterministic discrepancies for the protocol. They carry no statistical confidence level. The check is external to the Lean proofs and has no role as an axiom or bridge.
