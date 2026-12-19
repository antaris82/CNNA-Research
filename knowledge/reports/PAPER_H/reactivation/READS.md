# Two successive retained vectors predict the entire fixed-turn record

[RetainedClockDraft.lean](RetainedClockDraft.lean) · namespace `LocalStar.Rootless.RetainedClock` · direct imports `JoinedMeanDraft`, `StarBoundDraft` and [EdgeLiftDraft](EdgeLiftDraft.lean).

Take the two [joined stars](../selection/JOIN.md) at a pin $p$ and binary child $i$. Use $T=W_0^3$, $S=W_1^3$ and the orthogonal projection $M=(T+S)/2$ on the full real Ω energy completion. Fix one of the two single turns $W$ and read $r_j=MW^j x$ without replacing the input by its read.

## A closed rule on two reads

| Repeated turn | Projection $Q$ used in the rule | Lean step |
| --- | --- | --- |
| $W_0$ at the binary parent | $E_0$, the admitted child sum | `upper`, `upper_update` |
| $W_1$ at the transported ternary child | $I-E_0$, the complementary projection | `lower`, `lower_update` |

For either row the next pair is obtained by the same formula,

$$
(r,s)\longmapsto\left(s,\ M\big[2WQs-(2Qr-r)\big]\right).
$$

The theorem `tracks` proves that every iterate of this update on $(Mx,MWx)$ agrees with the pair of actual reads. The earlier identities `first_read` and `second_read` give $r_{j+3}=r_j$ in either experiment. The recurrence predicts the third read from the first two. For $W_0$ the [equal-energy counterexample](INTERLEAVE.md) excludes prediction from the current retained vector alone, even if total energy is supplied. Therefore two is minimal among positive lengths of consecutive retained-vector records for that turn. The [separate child witness](REVERSE.md) also proves minimality for $W_1$ from vector reads alone.

## Why these projections suffice

Write $J=2Q-I$, let $F=W^3$, and call the other completed triple $G$. In each row $QG=Q$ and $WJW=J$.

* For the upper turn, the shared projection satisfies $E_0S=E_0$. Its reflection is the right factor of $W_0$, so the reversal follows by cancellation.
* For the lower turn, every displacement $Tx-x$ belongs to the range of $E_0$. Thus $(I-E_0)T=I-E_0$. Reversal using the actual parent $D_1$ follows after changing the reference pin. To replace $D_1$ by $E_0$, observe that the sibling part $E_0-D_1$ is unaffected by $W_1$. The proof uses the native sibling read identity, then pairing preservation to show that $W_1$ fixes its image pointwise. The theorem `shared_reverse` gives reversal for $2E_0-I$. Negating this reflection gives the required $J$.

For $f=(I+F)/2$ we have $Wf=fW$, $Mf=M$ and $Qf=QM$. Expand $WJW=J$ at $fx$ to obtain $W^2fx=2WQfWx-2Qfx+fx$. Applying $M$ and using $M^2=M$ gives the displayed update. The proof uses only the native pairing and the maps on the full completion.

The two reads may fail to recover the complete preparation. For instance the earlier erased mode $y$ satisfies $My=0$, $W_0y=-y$ and $W_1y=y$. The experiment fixes the turn throughout. A switching word, a measurement that resets the state, and a physical duration per turn each require additional hypotheses.

The isolated draft compiled under Lean 4.35.0 using one worker and passed `leanchecker -v RetainedClockDraft`.
