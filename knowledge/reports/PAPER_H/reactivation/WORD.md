# A finite word of star turns on a fixed edge

[WordBoundDraft.lean](WordBoundDraft.lean) imports [TurnBoundDraft.lean](TurnBoundDraft.lean) and [EdgeLiftDraft.lean](EdgeLiftDraft.lean). The draft namespace is `LocalStar.Rootless.WordBound.`

A letter $(u,n,m)$ applies the actual star turn at node $u$ with arities $n+2,m+2$, carried to the common pin $p$. A schedule is a list of letters. In `run` the head acts **after** the tail. Theorem `run_append` therefore gives $U_{w\mathbin{++}v}=U_w U_v$. Theorem `run_pair` proves preservation of the pairing for all finite schedules, without an arity condition.

Fix an oriented edge $e=(a,c)$ and a lower arity index $k$. The hypotheses of `word_bound` are

- $k\ge\texttt{TurnBound.base}(a,c)$, a threshold determined by the labels of $a$ and by $c$,
- $k\le n\le m$ in every letter, as specified by `admissible`.

Let $q=k+2$, $r$ be the length of $w$, $e^\ast$ the unit vector of edge $e$ and $P_w(a)$ the parity of the number of letters rooted at $a$. Then

$$
\left\|U_w e^\ast-(-1)^{P_w(a)}e^\ast\right\|^2\le\frac{8r^2}{q}.
$$

The formal target is `SignMask.flip p (parity w)` applied to the edge unit. The theorem permits arbitrary root order, revisits and different admitted arities. The finite operators need not commute. Only the comparison signs compose by XOR.

## Why the estimate grows quadratically

`TurnBound.estimate_le` bounds one squared error by $d=8/q$. The sign of the edge after the comparison word can be either positive or negative. `parity_step` handles both signs. The next actual turn preserves the previous error by `EdgeLift.isometry`. To combine an earlier error vector $x$ and a new error vector $y$, `weighted` gives the identity

$$
s\|x+y\|^2+\|x-sy\|^2=(1+s)\|x\|^2+s(1+s)\|y\|^2.
$$

For an earlier nonempty word of length $s$, the bounds $\|x\|^2\le s^2d$ and $\|y\|^2\le d$ yield $\|x+y\|^2\le (s+1)^2d$ by discarding a nonnegative term and cancelling the positive integer $s$. This is `weighted_step`. The proof treats the empty word and singleton separately.

## Repeating a word

By `parity_append` and `parity_double`, every comparison sign cancels when the same word is executed twice. Theorem `double_bound` gives $\|U_w^2 e^\ast-e^\ast\|^2\le 32r^2/q$. This is an upper bound for a fixed edge. It gives a vanishing error when $r^2/q\to0$. At lengths comparable with $\sqrt q$ the bound alone decides neither convergence nor the presence of a nonzero response. Selection of the schedule remains a separate question.

All 12 theorems compiled with Lean 4.35.0. Separate axiom queries returned subsets of `propext` and `Quot.sound`.
