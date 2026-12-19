# Native proof of the one-site return bound

[RowBudgetDraft.lean](RowBudgetDraft.lean) · [Analytical calculation](ROW.md) · [Finite scheduling](GRID.md)

The native theorem concerns the full state on the named Ω energy completion pinned at the site $a$. It starts from the actual edge unit $e=e_{a,c}$ with $c<q$. The actual initial width is $q=\texttt{start}+2$. The inductive predicate `RowBudget.History` keeps the next parent width, state and parity. One step applies the actual `StarResonance.turn` with parent and child widths $p,m$ before advancing the next parent width to any $l\ge m$. The hypotheses $q\le p\le m\le l$ allow gaps, equal widths and arbitrarily many steps. Multiple uses of a fixed strict pair $p<m$ are excluded. The initial state with no turns is covered.

## Why a scalar recurrence suffices

Let $D=P(a,p)$ be the base projection, $E$ the summed child projection and $W=(2D-I)(2E-I)$. For the current state $x$ put $r=\langle e,x\rangle$. The induction retains $D(x-e)=x-e$. Indeed, `support` puts the entire child sum in the width-$m$ base sector, which also contains the width-$p$ base sector. The identity
$$
Wx-e=(x-e)-\big(2Ex-2D(2E-I)x\big)
$$
then gives `carries`. Inclusion transports the result to width $l$.

The [actual root projection](../local_global/StarOverlapDraft.lean) belongs to the visible span. For $z$ fixed by $D$, `projected` gives $\langle De,Ez\rangle=\mu\langle e,z\rangle$ by [compression](../local_global/StarCompressionDraft.lean), where $\mu=(m-p)/(p(m-1))$. Apply this to $z=x-e$, use $Ee=0$ and [the root mode and shift](../transport/EdgeReturnDraft.lean). The theorem `update` yields
$$
r'=-r+F_p+4\mu(r-1),\qquad F_p=2\big(1-(1-1/p)^2\big).
$$
This recurrence follows from the actual turn and the sector equality in the induction. Neither an infinite tail expansion nor a prescribed scalar trajectory is needed.

## A bound independent of the number of steps

Write $T_p=1/(p-1)$ and $B_q=F_q+8T_q$. Theorems `telescope` and `offset_bounds` give $0\le \mu$, $\mu+T_l\le T_p$ and $0\le F_l\le F_p$. By isometry and Cauchy–Schwarz, $|r|\le1$, so $-8\mu\le4\mu(r-1)\le0$. For $h$ executed steps set $d=r-(-1)^h$. The two inequalities propagated simultaneously by `advance` and `invariant` are
$$
d+8T_p\le B_q,\qquad F_p-d+8T_p\le B_q.
$$
In fact the updated error is $F_p-d+4\mu(r-1)$. The upper bound follows from the second inequality. The new second inequality follows from the first using $F_l\le F_p$ and $\mu+T_l\le T_p$.

Thus `both` bounds $|d|$ by $B_q$. For any row sign mask whose value at $a$ matches the history parity, `distance` proves
$$
\|x-(-1)^h e\|^2\le 2B_q.
$$
`distance_eps` turns this into a dyadic modulus uniform in the history. It uses $F_q\le8T_q$ and chooses $T_q\le\varepsilon_{i+5}$ to get squared distance at most $\varepsilon_i$. The estimate concerns this fixed admitted edge at the site. Comparing other roots, lifting to all fixed inputs and interpreting a continuous time each require additional arguments.

All 18 public theorems compiled under Lean 4.35.0 and passed individual module replay. The reported theorem axioms are subsets of `propext` and `Quot.sound`.
