# Why one retained vector also fails at the child

[ReverseReadDraft.lean](ReverseReadDraft.lean) · namespace `LocalStar.Rootless.ReverseRead` · direct imports `RetainedClockDraft`, `InterleaveDraft` and `SimplexAngleDraft`.

Use the same joined stars and the same retained projection $M=(T+S)/2$, where $T=W_0^3$ and $S=W_1^3$. For either binary child $i$ let $X$ be its binary contrast. The preparation `lost` is

$$
e=2D_1X-E_0X.
$$

Both summands lie in the range of $E_0$. Their $D_0$ projections cancel by the single-column and full-star compression identities. Thus $E_0e=e$, $D_0e=0$ and $W_0e=-e$, giving $Te=-e$. The equality $E_0S=E_0$ and self-adjointness imply $Se=e$. Hence $Me=0$.

## How the child turn reveals the difference

The test vector $c$ in `witness` is the ternary contrast for the old label zero transported to the original pin. Since $D_1 c=c$, the pairing $B(e,c)$ equals $B(X,c)$. The native old-label overlap gives the strictly positive scalar $\mathrm{ofQ}(\mathrm{r248CEnergy}(0,1))$ in `paired`. The ternary projection identity and the fixed sibling together give $E_0 W_1c=-c/2$ in `column`.

Suppose $E_0W_1e=W_1e$. On the shared range the reversal identity from `RetainedClock.shared_reverse` gives $B(W_1e,c)=B(e,W_1c)=-B(e,c)/2$. Pair preservation would then force

$$
B(e,c)=B(W_1e,W_1c)=-B(W_1e,c)/2=B(e,c)/4,
$$

contradicting the strict overlap. Thus `leaves` proves that $W_1e$ leaves the shared range.

Finally $S W_1e=W_1e$ since $S$ is a power of $W_1$. If $M W_1e=0$, then $T W_1e=-W_1e$. Every displacement of $T$ belongs to the range of $E_0$, so $W_1e$ would be in that range. The theorem `recovered` concludes $M W_1e\ne0$. Comparison with the zero vector proves `no_update`. One retained vector alone cannot predict the next child read on all preparations. This comparison does not fix a common nonzero preparation energy.

A further equal-energy corollary follows algebraically. This paragraph is a deduction on paper, outside the direct Lean statement of `no_update`. Let $z$ be the [retained unit reference](../selection/JOIN.md). Since $Te=-e$ and $Tz=z$, pairing preservation gives $B(z,e)=0$. Thus $z+e$ and $z-e$ have equal energies and both give $z$ initially. Their next retained outputs are $z+MW_1e$ and $z-MW_1e$ because $W_1z=z$. Equality would force $MW_1e=0$, and opposite outputs would force $z=0$. Both are impossible.

Together with [the two-read rule](READS.md) and [the parent obstruction](INTERLEAVE.md), **two consecutive retained vectors are necessary and sufficient for either fixed turn**. This counts consecutive reads, without a claim about the minimum dimension of an auxiliary memory or predictions under switching.

The isolated module compiled with Lean 4.35.0 using one worker and passed kernel replay with `leanchecker -v ReverseReadDraft`.
