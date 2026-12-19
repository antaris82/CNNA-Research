# What a larger displacement can select

[SwitchBudgetDraft.lean](SwitchBudgetDraft.lean) · [Native turns](../reactivation/OTHER.md) · [A different comparison by contrast](../frustration/CHOICE.md)

Work at one pin on the completed Ω energy space. Fix any family of pairing-preserving maps $W_j$. The lemma `native` supplies these hypotheses for [OtherRoot.move](../reactivation/OtherRootDraft.lean) at any specified sites and width indices, including two adjacent stars. Write
$$
d_j(x)=\|W_jx-x\|^2,\qquad x_{n+1}=W_{a_n}x_n,\qquad b_n=d_{a_n}(x_n).
$$
The additional selection rule `Maximal` asks that $d_j(x_n)\le b_n$ for every offered $j$. It leaves ties open. The proof takes a sequence satisfying this condition as input. It supplies neither an algorithm for comparing arbitrary completed real numbers nor attainment of a maximum over infinitely many choices. Replacing a turn during refinement can remove the previous option, in which case the comparison needs a new justification.

## A bounded sum of actual advantages

The previous turn keeps its own displacement, $d_{a_n}(x_{n+1})=b_n$, by isometry. The winning margin over repeating it is therefore
$$
g_n=d_{a_{n+1}}(x_{n+1})-d_{a_n}(x_{n+1})=b_{n+1}-b_n.
$$
For maximal choices, $g_n\ge0$. Every trajectory preserves $\|x_n\|^2$, so
$$
b_0+\sum_{n<m} g_n=b_m\le4\|x_0\|^2.
$$
The lemmas `unchanged`, `nonnegative`, `balance` and `bounded` prove these statements. The increasing quantity is a squared step length. The energy remains constant.

* By `return_tie`, if $x_k=x_i$, every comparison against the preceding turn between $i$ and $k$ ends in a tie. A single strict takeover excludes such a return.
* For every $\delta>0$, `no_persistent_margin` refutes $\forall n\,\exists k\ge n,\ g_k\ge\delta$. In ordinary real analysis the displayed sum bounds the number of such gains by $(4\|x_0\|^2-b_0)/\delta$. This allows infinitely many shrinking advantages and arbitrary tie changes.
* By `convergence_iff`, the full sequence converges strongly exactly when all offered turns fix $x_0$. Convergence forces adjacent distances to vanish. Monotonicity then forces every selected displacement to vanish. Conversely a common fixed point gives a constant sequence. This test concerns all consecutive states at a fixed family of turns. It does not exclude weak convergence, regional relaxation, convergence of sampled subsequences or a scaled limit across different families.

## What a common autonomous step would require

Even without the maximal rule, $g_n>0$ rules out a single nonexpansive map taking $x_n$ to $x_{n+1}$ and $x_{n+1}$ to $x_{n+2}$, by `observed` and `no_contraction_step`. The latter distance would have to be at most the former. This excludes an equal-duration isometric evolution of these three consecutive states on this same carrier. It leaves variable durations, additional memory, observations of a larger evolution and expansive state-dependent maps open.

Simultaneous execution has a separate consistency test. A common exact output requires equal displacements. Equality alone does not ensure the outputs coincide. For any proposed compromise $z$, `compromise` gives
$$
\|W_jx-W_kx\|^2\le2\|W_jx-z\|^2+2\|W_kx-z\|^2.
$$
These statements concern two proposed full outputs. Regional observations of a shared state can obey weaker conditions. No selection of a physical duration or of a measured outcome follows.
