# Paper D.2 · The length of a turn

**Companion to Theorem 12 and Appendix I.6–I.8.** The manuscript computes the polygonal energy from directed roots and gives the familiar real circle calculation at the end. Dot has since supplied a second proof inside the project’s real carrier. It fixes the unit of angle by a length. This note preserves the submitted manuscript and identifies the additional Lean results.

[Paper and proof map](README.md) · [Lean sources](https://github.com/antaris82/CNNA-Research/tree/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean) · [144 declarations](radian-anchors.tsv) · [Probe](RadianProbe.lean) · [Host report](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/REPORT.md)

## Which angle is being measured?

Use a single named unit pair $z$ at every width. Supply an orientation $\eta\in\{1,-1\}$ with $\eta\,\operatorname{Im}z\ge0$. Both signs work for $z=\pm1$. Write $v_k$ for its successive directed square roots, $M=2^k$, and $g_k=|1-v_k|$. The endpoints of the inscribed polygon are powers of the same turn. Consider the two numbers

$$
s_k=M\eta\,\operatorname{Im}v_k,\qquad L_k=M g_k.
$$

The first is built from an ordinate. The second is the sum of the actual chord lengths. Squaring the next root gives

$$
s_{k+1}-s_k=2^{k+1}(1-\operatorname{Re}v_{k+1})\,\eta\,\operatorname{Im}v_{k+1}.
$$

The increment is nonnegative. The [tail estimate](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadian.lean#L169) and a [specified Cauchy modulus](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadian.lean#L222) give a [limit](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadian.lean#L234) $R$. For $k\ge1$ the [chord comparison](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianCost.lean#L79) gives $0\le L_k-s_k\le 34g_k$. Since $g_k\to0$, [these lengths tend to the same value](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianCost.lean#L88). In particular the [upper half-circle length](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianSymmetry.lean#L111) $\pi_*$ is [positive](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianSymmetry.lean#L130).

## Why this agrees with the existing angle

Put $\alpha(x)=\mathrm{normalizedAngle}(x)$. This coordinate assigns one to a half-turn. The [halving](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianSymmetry.lean#L80) and [complement](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianSymmetry.lean#L243) identities imply that $R/\pi_*$ satisfies the existing angle characterization on the quadratic subfield. Its [uniqueness theorem applies there](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianNorm.lean#L163). Antitonicity, rational bounds from both sides and the continuity modulus from the existing real-angle construction give the [identity for the full native interval](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianNorm.lean#L260)

$$
R=\pi_*\alpha(\operatorname{Re}z).
$$

This argument reuses the project’s angle map and its modulus. It requires no identification of the project’s half-circle constant with a constant on a separate Mathlib carrier.

## What changes for arbitrary counts?

Let $w_N$ be the minimizing relative turn constructed in I.6. For every $N>0$, the [ordinate estimate](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianLimit.lean#L196) with [bound 34](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianLimit.lean#L26) gives

$$
0\le R-N\eta\,\operatorname{Im}w_N,\qquad
N(R-N\eta\,\operatorname{Im}w_N)\le 34^2.
$$

Consequently [the unsigned limit](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianNorm.lean#L302) is $R$. The [signed limit](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianLimit.lean#L289) is $\eta R$. The sign matters for the endpoint and drops out of the energy. The antipode is an example where two opposite minimizing turns give the same cost for $N\ge2$.

Since $L_k^2$ is the polygonal energy of I.7, [uniqueness of its limit gives](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianCost.lean#L120) $A=R^2$. Fix the free unit multiplier. For positive counts $N_q$ with $N_q/q^2\to\tau>0$ and $h\tau=1$, the [attaining family](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianCost.lean#L132) and [coefficient calculation](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/lean/AngleRadianCost.lean#L155) yield

$$
\lim C_{\min}=4\tau+\frac{R^2}{16\tau},\qquad
\lim C^{\mathrm{abs}}_{\min}=\left(4\tau+\frac{R^2}{16\tau}\right)|z_0|^2.
$$

The first quantity is the coefficient of initial energy. Recovering it by division requires $|z_0|^2>0$. Zero input gives zero absolute cost. The direction is supplied, the comparison fixes the bank length, and the time scaling is a hypothesis. Neither a choice of branch at every endpoint nor a physical clock follows from the cost formula.

## Evidence and scope

Dot authored and built the six modules. The [source inventory](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/declarations.tsv), [profiles](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/axiom-profiles.json) and [checksums](https://github.com/antaris82/CNNA-Research/blob/57f9ec2612a12f5de9d9fca1ac6a6c207039ba57/evidence/dot/d2-radian-final-20261229/SHA256SUMS) bind these inputs. The host reports six kernel replays, 107 profiles with propext and Quot.sound, and 37 with Quot.sound alone. The six source digests and the digests of the fourteen earlier modules used here agree with the files in the original host record and the [D.2 replay](../../candidates/staging/chatgpt/series-d2-replay-7ccf5859/). The declaration locations and recorded axiom sets have also been checked against the individual files.

For a separate replay start with the D.2 imports at the registered revision. Use the six AngleRadian files in the [same isolated directory](../../candidates/staging/chatgpt/series-d2-replay-7ccf5859/), in the import order of [RadianProbe.lean](RadianProbe.lean), then compare the results with [radian-anchors.tsv](radian-anchors.tsv). This combined probe gathers the individual queries. It carries no separate build verdict. Manuscript review, author evidence, independent replay and catalogue integration are distinct records.

## The angle at a finite count

Claude subsequently supplied [AngleDivide](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/AngleDivide.lean). Does the turn which actually minimizes the input divide the endpoint angle? The answer for the constructed turn is

$$
 N\alpha(\operatorname{Re}w_N)=\alpha(\operatorname{Re}z), \qquad N\ge1 .
$$

This [native statement](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/AngleDivide.lean#L191-L205) uses the existing real coordinate $\alpha$. It does not import an external trigonometric function. To see the connection with the finite cost, use $|1-w|^2=2(1-\operatorname{Re}w)$ on the unit circle. In the usual circle chart this becomes $4\sin^2(R/(2N))$ for the constructed root. The identity would fail for arbitrary roots. For example $(-1/2,\sqrt{3}/2)$ cubes to the identity, yet its normalized angle multiplied by three is two.

**Proof check.** For $N\ge2$ and $\operatorname{Re}z<1$, [refine the constructed turn](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/AngleDivide.lean#L64-L80) by $k$ successive directed halvings. The new path has $N2^k$ steps and reaches the same endpoint. Its interior signs make the global minimum theorem applicable. Compare the refined path with the constructed minimizer at that count in both directions. Their common positive count cancels, so [the squared chords agree](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/AngleDivide.lean#L83-L101). No uniqueness of a minimizing path was used.

Take the cofinal sequence $m=N2^{k+1}$. On one side $m^2|1-w_m|^2$ tends to $R(z)^2$. On the other side this is $N^2$ times the squared length of the polygon for $w_N$. [Nonnegativity identifies the square roots](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/AngleDivide.lean#L117-L138). At one step the endpoint gives the turn. At the identity all directed refinements are constant. The [general proof](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/AngleDivide.lean#L152-L176) derives that identity from a hypothetical failure on the remaining branch, using stability of equality on the project reals. It needs no decision of real equality. Cancelling the positive half-circle length gives the stated result.

**Evidence.** [Claude's host log](https://github.com/antaris82/CNNA-Research/blob/b383e897cf8ec7856613da2328c0e206367b221e/evidence/claude/d2-radian-57f9ec26/AngleDivide_axioms.log) covers [thirteen declarations](division-anchors.tsv). Nine use both permitted axioms, one uses only Quot.sound and three have no axioms. [Dot independently replayed the same source](https://github.com/antaris82/CNNA-Research/blob/7492b7a3b2306ae9b0f8de5c21bed881600ff2dd/evidence/dot/angledivide-review-b383e897/REPORT.md) with warnings treated as errors, checked the kernel and repeated [all thirteen queries](https://github.com/antaris82/CNNA-Research/blob/7492b7a3b2306ae9b0f8de5c21bed881600ff2dd/evidence/dot/angledivide-review-b383e897/logs/axioms.log). The source, declaration names and axiom sets match the table. [The verdict](https://github.com/antaris82/CNNA-Research/issues/109#issuecomment-8183377616) concerns this file. The assembled D.2 probe and the review of the manuscript have separate scopes. After the six radian modules, the original AngleDivide file is in the same [replay directory](../../candidates/staging/chatgpt/series-d2-replay-7ccf5859/). Use the separate [query list](DivideProbe.lean). The [numerical check](../review/division.mjs) computes the root by halving and integer remainders and reads the angle independently by atan2. It includes both orientations, the identity, the antipode, near-axis inputs and a nonminimal cubic root. The 1,792 trials and 7,168 refinement comparisons are numerical tests only.
