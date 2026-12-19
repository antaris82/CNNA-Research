# A first crest and a refinement test

The experiment in [JOINT](../transport/JOINT.md) repeats one upper and one lower double turn. Use the same input and probe $x=e_{u,i}$ at every stage. Keep $q,m,l$ fixed within each history and take **arbitrary** increasing integer triples $2\le q<m<l$ with $q\to\infty$ across histories. Each view retains the initial segment of the ordered alphabet. Passing several thresholds at once here means using the projections at the chosen widths. It makes no claim that their word equals the product of all skipped turns. All results below are analytical.

## Uniform separation

Let $\mu=\mu(q,m)$ and $\nu=\mu(m,l)$ as in [BALANCE](BALANCE.md). Put
$$
p=\frac{\mu}{\mu+\nu},\qquad
\lambda=\frac{1/q-1/m}{1/q-1/l},\qquad
a_j=1-A+A[\eta\cos(jf)+(1-\eta)\cos(js)]
$$
with $f=\theta_+$, $s=\theta_-$, $A=\rho_q\rho_m$. Uniformly over these triples,
$$
f\sim4\sqrt{\mu+\nu},\qquad
s\sim4\sqrt{(1-\rho_q^2)\frac{\mu\nu}{\mu+\nu}},\qquad
\eta\sim p\sim\lambda,\qquad
1-\eta\sim1-p\sim1-\lambda .
$$
Each equivalence has relative error $O(1/q)$. Indeed $P=8\mu(1-\mu)$ and $Q=8\nu(1-\nu)$ have size $O(1/q)$. The quadratic coefficients of JOINT satisfy $B=(P+Q)(1+O(1/q))$, $C=(1-\rho_q^2)PQ$ and $C/B^2=O(1/q)$. Its larger root is $s_+=B(1+O(1/q))$ and $s_-=C/s_+=O(\min(P,Q)/q)$. In the weight formula $\eta=(P-s_-)/(s_+-s_-)$ the other numerator is $s_+-P=Q-\rho_q^2PQ/2-s_-$. This proves both relative estimates even for very unequal widths. Use $1-\cos t\sim t^2/2$ with relative error $O(t^2)$ and $\mu=(1/q-1/m)/\rho_m$ and likewise for $\nu$.

Hence $s/f=O(q^{-1/2})$, but an oscillation can lose all limiting weight. For instance $(q,q+1,2q)$ has $\lambda\to0$, and $(q,2q,2q+1)$ has $\lambda\to1$.

## No supplied period needed for a window

Let $N$ be the first $j\ge1$ for which $a_{j-1}<a_j\ge a_{j+1}$. This retrospective rule uses only comparisons of signed returns. It needs one following sample and exact resolution. For sufficiently large $q$ such a crest exists and
$$
|Nf-2\pi|\le f/2+O(q^{-1}).
$$
To see this, the sign of $a_j-a_{j-1}$ at $t=(j-1/2)f$ is the sign of
$$
D(t)=-\sin t-b\sin(rt),\qquad
r=s/f,\quad b=\frac{(1-\eta)\sin(s/2)}{\eta\sin(f/2)}.
$$
The uniform estimates give $br=O((1-\rho_q^2)\nu^2/(\mu+\nu)^2)=O(1/q)$. Thus on $[0,2\pi+1]$ both the perturbation and its derivative are $O(1/q)$. On $(0,\pi]$ the sign is negative for large $q$. On $[\pi,4\pi/3]$ the function is strictly increasing, then positive through $5\pi/3$, then strictly decreasing through $2\pi+1$. Its second positive zero $z$ lies in $[5\pi/3,2\pi]$ with $2\pi-z=O(1/q)$. Since $f\to0$ the grid meets the positive interval and the first crest brackets $z$ between $(N-1/2)f$ and $(N+1/2)f$.

## Which variance survives?

Over any $N$ consecutive samples starting at $n$, the averages of $\exp(ikjf)$ for $k=1,2$ have magnitudes $|\sin(kNf/2)|/(N|\sin(kf/2)|)=O(f)$ since $\mu\ge1/q^2$. The slow term varies by at most $Ns=O(q^{-1/2})$. Expanding both moments gives, uniformly in $n$,
$$
\overline a=(1-\lambda)\cos(ns)+O(q^{-1/2}),\quad
\overline{a^2}=(1-\lambda)^2\cos^2(ns)+\lambda^2/2+O(q^{-1/2}).
$$
Consequently the variance tends to $1/8$ **if and only if** the intermediate width asymptotically bisects the gap in reciprocal arity, $\lambda\to1/2$. Exactly the same limits hold with any fixed positive integer multiple of $N$. The choice of a first crest is a diagnostic convention. The limiting variance alone cannot select it.

For fixed increments $m=q+d$, $l=m+e$, the leading rates are $4\sqrt{d+e}/q$ and $4\sqrt{2de/(d+e)}/q^{3/2}$. The comparison below keeps both outer widths fixed and changes only the intermediate view.

| Intermediate width for $l=q+3$ | Limiting fast weight | Limiting variance |
|---|---:|---:|
| $q+1$ | $1/3$ | $1/18$ |
| $q+2$ | $2/3$ | $2/9$ |

The leading rates agree in these two histories. Even their limiting slow-scale signals after averaging differ. With all consecutive single-label thresholds retained, $d=e=1$ gives $1/8$. Thus it matters whether those thresholds are compulsory. The rule reads an already running history and does not cause a first turn, compel another turn, or fix a physical unit. See [scale_check.py](scale_check.py) for finite checks.
