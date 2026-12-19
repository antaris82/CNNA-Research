# What must be retained for a return?

[ContrastMemoryDraft.lean](ContrastMemoryDraft.lean) · namespace `LocalStar.Rootless.ContrastMemory` · direct import `JoinedMeanDraft`

Use the [actual joined updates](../selection/TICKS.md) on the same named real Ω energy completion $H$. Here $T$ is the completed triple at the first star and $S$ the transported triple at its chosen child. Write $M=(T+S)/2$ for the stable read `JoinedMean.keep` and $C=(T-S)/2$ for the signed contrast. These are operators on vectors. No outcome probabilities enter the calculation.

## What the original triples can do

For every finite word $P$ of completed $T,S$ steps, including the empty word,

$$
MP=M,\qquad PM=M.
$$

Theorems `steps_keep` and `steps_after` distinguish reading after a word from running a word on an already reduced vector. On the native probe $x=y+z$, the discarded direction $y$ is odd for $T$ and fixed by $S$. The retained direction $z$ is fixed by both. Once only $Mx=z$ remains, every such word leaves $z$ unchanged. Starting with $My=0$ leaves zero. This statement concerns the two completed triples. It imposes no restriction on different operations, individual turns within a triple or access to a stored input.

## What the contrast remembers

The native pairing gives
$$
CM=MC=0,\qquad C^2=I-M,\qquad
x=Mx+C(Cx),\qquad
\langle Mx,Mw\rangle+\langle Cx,Cw\rangle=\langle x,w\rangle.
$$

Theorems `CM`, `MC`, `C_square`, `recover` and `split_pair` use the self-adjoint triples and their actual common projection. The contrast is an isometric involution on $\ker M$. Its image is exactly $\ker M$ and it vanishes exactly on stable vectors. The map $x\mapsto(Mx,Cx)$ has image $\operatorname{ran}M\times\ker M$ by `image_exact`.

Every exact decoder with input $(Mx,a(x))$ requires the auxiliary data $a$ to separate all vectors with the same $M$-reading. If the combined encoding also preserves pairings, the auxiliary pairing on each pair of inputs must equal $\langle Cx,Cw\rangle$. In particular the auxiliary variable must preserve every pairing on $\ker M$ itself. This is the information requirement in `memory_required`, `memory_gram` and `memory_on_kernel`. It gives no universal bit count or dimension claim for arbitrary encodings.

| Native input | Stable read | Signed contrast | Total energy | Contrast energy |
|---|---|---|---|---|
| $y+z$ | $z$ | $-y$ | $2$ | $1$ |
| $-y+z$ | $z$ | $y$ | $2$ | $1$ |

The two unit modes are orthogonal. The proofs `split_probe`, `other_split`, `equal_budgets` and `no_energy_decoder` show why even the two energy readings together with $M$ cannot recover the input.

## A reversible protocol and its limit

Introduce a second copy of $H$ and apply one fixed update
$$
U(x,a)=(Mx+Ca,\ Cx+Ma).
$$

The sum of its two outputs is $T(x+a)$ and their difference is $S(x-a)$ by `sum_channel` and `difference_channel`. The update uses the two native triples in these coordinates. The second register, its blank initialization and this execution rule are additional choices. The existing delay construction in `Phase3_0185.GenesisDRPDelayDilation` uses related sum and difference coordinates for a lateral operator. The present proof uses `MeanResponse.paired_outputs` and `JoinedMean.actual` for the two specific joined triples.

Theorems `lift_pair`, `lift_square`, `alternating` and `stable_throughout` give pairing preservation, $U^2=I$, and a stable $M$-reading in both registers for all times. From a blank register the trajectory alternates between $(x,0)$ and $(Mx,Cx)$. In particular $(z,-y)$ returns to $(y+z,0)$ in one further step. The stored contrast supplies the missing information.

This is a reversible implementation of **one** reduced step. At the second step the first register returns to $x$ while $M^2x=Mx$. Theorem `permanent_read_excludes_return` gives a general test. If a fixed observation of an enlarged trajectory agrees with $M^n x$ at every step including $n=0$, the enlarged state cannot return exactly to its initial value at any positive step for $Mx\ne x$. Thus `no_periodic_lift` excludes every globally periodic update for that stronger specification. Aperiodic implementations and approximate returns require separate analysis.

The isolated module compiled with Lean 4.35.0 using one thread and passed module replay. All 55 public theorems returned only `propext` and `Quot.sound` in the axiom query. No integrated release or independent review is claimed.
