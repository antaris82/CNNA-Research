# Which part of the mean is selected by the two regional requests?

[SharedConflictDraft.lean](SharedConflictDraft.lean) · namespace `LocalStar.Rootless.SharedConflict` · imports [ContrastMemoryDraft](../reactivation/ContrastMemoryDraft.lean) and [InterleaveDraft](../reactivation/InterleaveDraft.lean)

Fix a [joined pair](../selection/JOIN.md) at a pin $p$ and a selected binary child $i$. Use the actual ternary cut $P=D_1$ and the binary parent's sum of child projections $U=E_0$. They satisfy $PU=UP=P$. Let $T=W_0^3$ and $S=W_1^3$, with mean $M=(T+S)/2$ and contrast $C=(T-S)/2$. For a fixed preparation $x$ take the two simultaneous [regional requests](../selection/TICKS.md) $Uw=UTx$ and $Pw=PSx$. Their unweighted squared loss is

$$
L_x(w)=\|Uw-UTx\|^2+\|Pw-PSx\|^2.
$$

Both requests have individual solutions. The equal weighting and the freedom to choose any output $w$ in the named energy completion are explicit modeling choices. The loss is the sum, with no division by two.

## Exact minimization

Put $b=PCx$ and $w_*=Tx-b$. Then $Uw_*=UTx-b$ and $Pw_*=PMx=PSx+b$. For $a=U(w-w_*)$ and $d=P(w-w_*)$, the errors are $a-b$ and $d+b$. Their mixed terms cancel since $b$ belongs to the ranges of both orthogonal projections. Theorem `excess` gives

$$
L_x(w)=2\|PCx\|^2+\|U(w-w_*)\|^2+\|P(w-w_*)\|^2.
$$

Hence the minimum vanishes exactly when the two requests agree on the shared cut. Theorems `attained`, `minimal`, `minimizing_iff` and `shared_target` give the minimum and identify **all** minimizers by $Uw=Uw_*$. In particular $Pw=PMx$ is forced. The component in $\ker U$ is free. On the sibling part $U-P$ the minimizing output retains the first prescription $(U-P)Tx$.

## Three preparations on the same pair

| Preparation | Native consequence | Lean |
|---|---|---|
| Shared unit mode $y_i$ | $Cy_i=-y_i$ and $Py_i=y_i$, so the minimum is 2. | `unit_gap`, `strict_gap` |
| [Erased packet](../reactivation/INTERLEAVE.md) $r$ | $Tr=r$, $Sr=-r$ and $Pr=0$, so the regional minimum is zero despite opposite full outputs. | `packet_no_gap` |
| Sibling unit mode $y_j$ with $j\ne i$ | $L_{y_j}(Ty_j)=0$ while $L_{y_j}(My_j)=1$. | `sibling_free`, `sibling_cost`, `sibling_strict` |

For the last row, the first triple negates $y_j$ and the second triple preserves its $U$ reading. The sibling mode is invisible to $P$. The whole-vector mean therefore loses a unit of information where only one regional request applies. Its shared reading is optimal even in this example. The existence of a conditional regional mismatch neither rules out every compatible preparation nor specifies a sequence of turns.

The isolated module passed compilation and `leanchecker` with Lean 4.35.0. All 26 explicit public theorems use only `propext` and `Quot.sound` as reported by the axiom query.
