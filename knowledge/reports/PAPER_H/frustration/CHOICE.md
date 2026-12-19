# Can the next turn be selected by reducing disagreement?

[StrictChoiceDraft.lean](StrictChoiceDraft.lean) · [EqualConflictDraft.lean](EqualConflictDraft.lean) · [Previous parent packet](../reactivation/INTERLEAVE.md) · [Previous child witness](../reactivation/REVERSE.md)

Fix any comparison pin $p$ and either admitted binary child $i$ in the joined $2\to3\to9$ pair. On the full named real Ω energy completion put $U=W_0$, $V=W_1$, $T=U^3$, $S=V^3$, $M=(T+S)/2$ and $C=(T-S)/2$. Write $\mathcal E$ for the squared energy norm.

Consider the **additional decision rule** of preferring the individual turn with lower subsequent cost $F(x)=\mathcal E(Cx)$. Since each turn preserves energy and
$$
F(x)+\mathcal E(Mx)=\mathcal E(x),
$$
this is equivalent to comparing the two resulting retained energies and preferring the larger. No probabilities or state replacement are used.

## Strict preferences and a positive tie

| Input | Current retained vector | Parent read after one turn | Child read after one turn | Smaller subsequent cost |
|---|---|---|---|---|
| Parent packet $r$ | $0$ | Positive energy | $0$ | Parent |
| Child witness $e$ | $0$ | $0$ | Positive energy | Child |
| Previously studied blind mode $y$ | $0$ | $0$ | $0$ | Tie at cost one |

Theorems `StrictChoice.prefers_parent`, `prefers_child` and `tie` are native statements for the actual pair. Both strict inequalities use positive scalar tests and the completion Cauchy–Schwarz inequality. This matters constructively because inequality with zero alone need not exhibit a positive gap.

* For $r$, the test vector $-D_1X$ pairs with $MUr$ to give $1/32$ by the signed parent reading.
* For $e=2D_1X-E_0X$, take the old ternary contrast $c$ of `ReverseRead.witness` and $h=(I-E_0)Vc$. Then $Th=h$, $SVe=Ve$, and
  $$
  \langle h,MVe\rangle=\langle h,Ve\rangle=(1-1/4)\langle e,c\rangle>0.
  $$
  The second equality uses $E_0Vc=-c/2$, $\langle Ve,c\rangle=-\langle e,c\rangle/2$ and preservation of the pairing. The base pairing is the positive binary single-column compression scalar.
* On $y$, $Uy=-y$ and $Vy=y$. Disagreement is positive yet neither choice lowers it.

## Matching both total energy and current cost

The blind unit $y$ is orthogonal to both $r$ and $e$. Indeed $E_0r=0$ and $E_0y=y$. For the second claim use $D_1y=y$, $D_0y=0$ and $D_0X=X$. Adding any scalar multiple of $y$ leaves the current read and both one-turn reads unchanged.

Set $\delta=\mathcal E(r)-\mathcal E(e)$ and define
$$
x=r+\tfrac{\delta-1}{2}y,\qquad v=e+\tfrac{\delta+1}{2}y.
$$
The two added squared amplitudes differ by $\delta$. Hence $Mx=Mv=0$ and $\mathcal E(x)=\mathcal E(v)=F(x)=F(v)$. The strict preferences remain opposite. This is `EqualConflict.opposite`.

The theorem `EqualConflict.no_selector` excludes **every** Boolean function of the retained vector, total energy and current cost that implements the strict decisions for all preparations, even if it is unrestricted on ties. The result allows decisions based on the full preparation, further probes or additional dynamical structure. It gives no autonomous switching law or visit frequency.
