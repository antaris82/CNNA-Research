# A static incompatibility and a conditional alternating order

[SchurConflictDraft.lean](SchurConflictDraft.lean) · namespace `LocalStar.Rootless.SchurConflict` · direct import [JoinedSchurDraft.lean](../selection/JoinedSchurDraft.lean)

## Which terms compete?

Consider a pair of neighboring free centers with values $x,y$. The connecting edge occurs once. The fixed external values at the two centers have nonempty lists of lengths $n,m$, means $u,v$ and sums of squared deviations $V_L,V_R$. The native field is `QStar`. By `JoinedSchur.primitive` this model is the finite marked-star energy for the supplied traces. The minimization keeps these traces fixed. In a realization by distinct external vertices neither free center is also prescribed as an external value.

$$
E(x,y)=V_L+n(x-u)^2+V_R+m(y-v)^2+(x-y)^2.
$$

Treat the two external star terms and the connecting edge as **three** local demands. Their separate minima are $V_L,V_R,0$. Their common minimizer would require $x=u$, $y=v$ and $x=y$. The exact gap at the coupled optimum $(X,Y)$ is

$$
E(X,Y)-(V_L+V_R)=\frac{(u-v)^2}{1+1/n+1/m}.
$$

Theorems `side_optimal`, `gap_identity`, `gap_positive` and `frustrated` use the existing global minimum and show that this price is positive exactly when $u\ne v$. The decomposition matters. Taking the two coupled balance equations as demands would give zero conflict, since the joint optimum satisfies both. Taking every external edge separately instead would also count the within-side variances. The positive price above is compatible with a unique stationary minimizer.

## What selects the next update?

For a separate dynamical test, permit one exact coordinate minimization per step. With the opposite center held fixed, the updates and their actual energy gains are

$$
U_L(y)=\frac{y+nu}{1+n},\qquad d_L(x,y)=(1+n)(x-U_L(y))^2,
$$
$$
U_R(x)=\frac{x+mv}{1+m},\qquad d_R(x,y)=(1+m)(y-U_R(x))^2.
$$

Theorems `left_drop` and `right_drop` express the pre-update energy as the new energy plus the corresponding gain. At the independently minimized start $(u,v)$,

$$
d_L=\frac{(u-v)^2}{1+n},\qquad d_R=\frac{(u-v)^2}{1+m}.
$$

Assume the rule chooses the greater gain, allowing either choice at equality. For unequal means the side with fewer external entries goes first by `smaller_first` and its relabeling. Equal counts tie. Theorem `tie_example` gives one external value on each side, zero and one. The gap is $1/3$ and both initial gains are $1/2$.

After a left update the left gain is exactly zero. The right gain must be strictly positive unless the system is balanced. The converse holds after a right update. These are `drop_done`, `force_right` and `force_left`. For $u\ne v$ both coordinates start away from their respective coupled optima. Each update is injective in its input, so both inequalities survive every finite sequence of these operations by `path_away`.

Thus `schedule_iff` proves that a schedule from this start obeys the greater-gain rule at every step **if and only if** its first choice maximizes the gain and every subsequent choice alternates. Theorem `either_start` gives both entire schedules at equal counts. The alternation implies equal visit counts after any even number of steps. A choice of the greater gain is needed to prefer the smaller side at the start. Once an exact update has been made, requiring strict decrease alone forces a change of side.

## What remains external?

At fixed traces the alternating return factor $1/((1+n)(1+m))$ from `JoinedSchur.return_error` is strictly between zero and one. If the first star has two children including the connecting child, and that child has three external children, the counts are $n=1,m=3$ and this factor is $1/8$. The corresponding counts for three and nine are $n=2,m=9$, with factor $1/30$. This arithmetic illustrates the finite trace convention. It does not identify a Schur update with either of the energy-preserving response turns.

The choice of fixed traces, the initial independent means, the permitted single-center updates and the selection rule are explicit hypotheses. A simultaneous solution already reaches $(X,Y)$ without a schedule. The local law supplies no duration, universal rate, automatic execution across Ω or detector outcome.

All 29 public statements compiled with Lean 4.35.0. Their separate axiom queries returned only `Quot.sound`. The isolated module passed `leanchecker`.
