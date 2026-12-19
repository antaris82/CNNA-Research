# Can repeated turns discharge the conflict?

[ConflictDynamicsDraft.lean](ConflictDynamicsDraft.lean) · [one-step comparison](CHOICE.md) · [cost](COST.md)

Fix the joined resonant pair and use $W_0,W_1$ for individual turns. Write $M=(W_0^3+W_1^3)/2$, $C=(W_0^3-W_1^3)/2$, $F(x)=\|Cx\|^2$. The loss in this test concerns the two full outputs.

## A finite criterion for all future words

The identity $F(x)+\|Mx\|^2=\|x\|^2$ gives `maximal`. At maximal cost, $Mx=0$. For such an input, `no_release` proves

$$
F(W_0x)=F(W_1x)=\|x\|^2
\quad\Longleftrightarrow\quad
\forall\text{ finite words }w,\quad F(W_w x)=\|x\|^2.
$$

Indeed both one-turn reads vanish in that case, and the [previous invariant subspace result](../reactivation/README.md) propagates the vanishing to every word. Energy is preserved. The unit $y$ has cost one after every word (`blocked`). Other preparations with vanishing mean have strict preferences for different turns as [shown here](CHOICE.md). Neither maximal initial cost nor preservation of energy prescribes a change of side.

## A constraint on a proposed arrow of time

Each individual turn has sixth power equal to the identity on this pair. If a real function $g$ on preparations satisfies $g(W_jx)\le g(x)$ for **both** turns at **every** input, its values around each six-step cycle form a closed nonincreasing chain. Every inequality is an equality. By induction $g(W_wx)=g(x)$ for every finite word (`constant_on_six`, `no_common_descent`).

There can be no strict decrease under those universal hypotheses. A policy that permits only selected turns at a given state could evade them. So could a change of the state space or of the update law. The [two-center relaxation](SCHUR.md) uses just such a different update. None of these results supplies elapsed durations, a continuous time generator or a rule for a single measurement event.
