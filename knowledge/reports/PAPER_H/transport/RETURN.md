# Two signed returns determine the entire even-step trace

[EdgeReturnDraft.lean](EdgeReturnDraft.lean) · namespace `LocalStar.Rootless.EdgeReturn` · [root-edge estimate](../reactivation/ROOT.md) · [global discrepancy](../frustration/GLOBAL.md)

Keep the root $p$, the two actual arities $q=k+2\le m+2=h$ and the admitted label $i<q$ fixed during a run. Use the actual edge unit $e=e_{p,i}$ as preparation and test vector. Let $D$ be the parent cut and $E$ the child sum. Define

$$
W=(2D-I)(2E-I),\quad
\mu=\frac{h-q}{q(h-1)},\quad r=4\mu-2,\quad b=(1-1/q)^2.
$$

Write $a(y)=\langle e,y\rangle$. By `coordinate` this is the signed edge coordinate in the energy completion. The previous `GlobalConflict.limit` recovers twice this reading from the limiting discrepancy of a separate growing-view comparison at fixed $y$. This identification makes no assertion about measuring both alternatives of a run.

## Why the increments close

For any input $y$ put $g(y)=\langle De,y\rangle$. The [projection formula](../local_global/StarOverlapDraft.lean) identifies $De$ with a multiple of the native visible contrast. The visible-mode recurrence from [StarStride](../local_global/StarStrideDraft.lean) thus yields

$$
g(W^2 y)=r g(Wy)-g(y).
$$

Since $Ee=0$, the child reflection negates $e$. The parent reflection preserves the parent read. Together they give $a(Wy)-a(y)=2g(Wy)$. It follows that both the first difference and the two-step difference $J(y)=a(W^2y)-a(y)$ satisfy the same recurrence. Taking every second value gives

$$
J(W^4 y)=(r^2-2)J(W^2 y)-J(y).
$$

These are `mode_recurrence`, `step`, `shift_recurrence`, `jump_recurrence` and `even_recurrence`. In particular the argument does not assume that $e$ belongs entirely to a rotating plane.

## Calibration and prediction

Set $u_n=a(W^{2n}e)$. The exact initial data are $g(e)=b$, $g(We)=-b$, $u_0=1$. Theorems `first_two`, `first_offset` and `calibration` give

$$
u_1-1=-8\mu b,\qquad J(We)=rJ(e),\qquad u_2-1=r^2(u_1-1).
$$

For $q<h$ the first change is nonzero (`changes`). Thus $u_1,u_2$ identify the coefficient $r^2$ uniquely. Theorem `sample_calibration` expresses uniqueness without division. With $v_n=u_{n+1}-u_n$ we have

$$
v_{n+2}=(r^2-2)v_{n+1}-v_n.
$$

The squared chord of the actual first double step is $2(1-u_1)$ by `chord`. Theorems `sample_recurrence` and `prediction` show that any second star with ordered arities, even at another root and with another admitted label, gives the same entire even return trace if its first two signed returns agree with those of the strict first star.

## Three-turn resonance test

For strict arity growth the equality $J(We)=-J(e)$ is equivalent to $r=-1$ because $J(e)$ is nonzero. This is equivalent to $4\mu=1$. Theorem `resonance` combines this observation with [the arity classification](../local_global/StarSamplingDraft.lean). Exactly $(q,h)=(2,3)$ and $(3,9)$ have this cancellation of the two overlapping double-step changes. Testing it requires the signed raw-edge readings at steps zero through three. No duration or schedule is selected.

The comparison uses exact signed values at a specified stride. The small denominator $1-u_1$ carries no claim of stable inversion at finite precision. The argument predicts this observable under repetition of a fixed turn. It does not choose the root, prescribe a switch, orient time, or furnish a strong group limit.
