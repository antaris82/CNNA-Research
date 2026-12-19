# Which states return after three turns?

[StarPeriodDraft.lean](StarPeriodDraft.lean) · namespace `LocalStar.Rootless.StarPeriod` · direct import `StarSamplingDraft`

Fix one node and two actual arities $q<m$ on the named Ω energy completion. The parent projection is $D$ and $E$ sums the $q$ admitted child projections of arity $m$. Put $R=2D-I$, $M=2E-I$, $W=RM$ and $T=W^3$. For the return results assume $4\mu=1$, where $\mu=(m-q)/(q(m-1))$. By [the earlier classification](../local_global/SAMPLING.md) this means $(q,m)=(2,3)$ or $(3,9)$. Lean arity indices are two less than the actual arities.

## Whole carrier

The earlier `LocalStar.Rootless.StarResonance.factor` gives $DT=DTD$. This identifies a closed reading after three turns. The new result uses both ordered reflections to derive

$$
DT=TD,\qquad ET=TE,\qquad T^*=T,\qquad T^2=W^6=I.
$$

Here an adjoint identity means equality of the native pairings on the full real carrier.

1. `turn_pair` and `triple_pair` prove pairing preservation. The two self-adjoint reflections give $T^*=RTR$ by `reverse_pair`. This step does not use resonance.
2. Since $DR=D$ and $DT=DTD$, the reversed word satisfies $DT^*=DTR=DT$. Thus $\langle x,TDy\rangle=\langle DTx,y\rangle$ by `projected_pair`. Applying this identity to $Dx$ and using $DT=DTD$ gives $DT=TD$ by `triple_parent`.
3. Hence $TR=RT$ and $T^*=T$ by `triple_reflection` and `triple_self`. Pairing preservation gives `sixth`. Commutation with $W$ and $R$ also gives commutation with $M$ and $E$ by `triple_child_reflection` and `triple_children`.

The proof adapts the reversal argument in `LocalStar.Rootless.r247_period_six_of_cubic`. That theorem and `LocalStar.Rootless.r251_all_pair_period_cases` concern two single sector anchors. The present $E$ is a sum, with its reflection identities derived from the sibling calculation.

## Active contrasts

For every visible contrast $v$, `LocalStar.Rootless.StarStride.recurrence` reduces at resonance to $y_{j+2}=-y_{j+1}-y_j$ for $y_j=\langle v,W^j x\rangle$. Hence $y_3=y_0$ for every $x$ by `visible_read`. Self-adjointness now gives $Tv=v$. The commutation with $E$ fixes the detail and its normalized partner,

$$
d=\mu v-Ev,\qquad u=\frac{d}{\sqrt{\mu(1-\mu)}},\qquad
Tv=v,\quad Td=d,\quad Tu=u .
$$

These are `triple_visible`, `triple_detail` and `triple_transfer`. The gain and normalization are inherited from [the star compression](../local_global/STAR.md). A return after three turns on these vectors and a return after six on the full carrier impose upper bounds on periods. Minimal periods require separate exclusion of shorter returns. These results do not equate $T$ with the identity everywhere or specify a physical duration.

The isolated draft compiled with Lean 4.35.0 using one thread and passed module replay. The axiom query for all 17 public theorems returned only `propext` and `Quot.sound`.
