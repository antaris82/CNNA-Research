# A turn at a different root

Fix a pin $p$ and a native unit edge $e=e_{a,c}$ on the named Ω energy completion. The star rooted at $u$ has parent arity $q=n+2$, child arity $M=m+2\ge q$ and turn $W_u=(2D-I)(2E-I)$. Here $D=P_{u,q}$ and $E$ sums the admitted child projections of arity $M$. Transport to $u$ and back preserves the pairing by `OtherRoot.move_pair`. All names below have prefix `LocalStar.Rootless.`.

## A threshold independent of the other root

[OtherRootDraft.lean](OtherRootDraft.lean) uses `RootLayerDraft`, `StarBoundDraft` and `Phase3_0010.PresentedClosure`. Let $b(a)$ be `ArityEmbedding.bound` on `OtherRoot.labels a`. This list contains the side labels up to the spine and is empty on the spine. Every further incoming spine label is zero. For $n\ge\max(b(a),c)$ and every $u\ne a$,

$$
\|W_u e-e\|^2 \le 4(2/q-1/q^2).
$$

* If $a$ lies outside the cone of $u$, the parent and all admitted child projections annihilate the edge. The two reflections therefore fix it in composition, at every arity. See `outside_fixed`.
* Otherwise $u$ is a strict ancestor. `step_labels` and `reach` show that a path to $a$ from **any** ancestor uses admitted labels at this threshold. `child_reach` chooses the first outgoing child on the path. Since $m\ge n$, the range of $P_{a,q}$ lies in the parent and that child projection. `common_fixed` proves that both reflections fix $y=P_{a,q}e$.
* Pair preservation gives $\|W_u e-y\|=\|e-y\|$. The squared triangle estimate gives $\|W_u e-e\|^2\le4\|e-y\|^2$. `other_comparison` bounds this by the exact [root sign error](ROOT.md). The explicit `other_modulus` and existential `other_limit` are uniform in $u\ne a$ and $m\ge n$.

## Arbitrary powers of one star

[OtherPowerDraft.lean](OtherPowerDraft.lean) imports `TurnBoundDraft`. The same $y$ is fixed by **every** power of this star. `OtherPower.comparison` and `OtherPower.uniform` prove the same bound simultaneously for every $W_u^r$, including zero turns. Thus $u,n,m,r$ may all vary between trials, provided $u\ne a$, $m\ge n$ and the threshold holds. The proof keeps the star fixed within each power. A sequence of different stars within one trial needs a separate composition estimate.

## Single-turn estimate for mixed words

[TurnBoundDraft.lean](TurnBoundDraft.lean) combines `OtherRootDraft` and `SignMaskDraft`. Write $S_u$ for `SignMask.flip p (SignMask.row u)`. It negates edges based at $u$ and fixes the others. `TurnBound.estimate` and `estimate_le` give, for every $u$ including $a$,

$$
\|W_u e-S_u e\|^2\le 8/q\le 8/(k+2)
\quad\text{if}\quad \max(b(a),c)\le k\le n\le m.
$$

`move_neg` handles the opposite input sign. The threshold depends on the edge. None of these estimates takes a supremum over moving edge labels.
