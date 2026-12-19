# What does the order of word extension fix?

[RootlessClockDraft.lean](RootlessClockDraft.lean) works on the actual rootless Ω with the distinguished axis label zero. Write $u\cdot c$ for `omegaStep`. Each new label is prepended in the native word representation. Here labels following a node are printed in execution order.

## An obstruction and a classification

`RootlessClock.no_first_stage` excludes every function from Ω nodes to `TreeN` strictly increasing on every edge. If it existed, every node would have stage at least $k$ for every natural $k$, by induction using its predecessor. This even excludes ties at distinct siblings as a way to repair a global natural stage count with strict progress on each edge. A schedule of a finite patch or a forward cone can still have a first stage. A construction history of the *description* of Ω need not be a parent-first timestamp of its nodes.

Allow signed integer timestamps and impose a precise additional assumption. The duration of each extension depends only on the particular child label, with cost $w(c)$ a tree natural. Thus
$$
T(u\cdot c)=T(u)+w(c).
$$
For each $w$, `clock_step` and `classify` give existence and uniqueness up to a common integer translation. Assign $z w(0)$ to spine location $z$, then sum the costs of labels along each attached path. The uniqueness proof propagates equality at a pin through both directions of primitive connectivity. For unit increments `uniform` identifies this clock with `omegaHeight` up to translation.

## What survives a fixed first increment and strict child order?

Require strictly positive, strictly increasing label costs and normalize $w(0)=1$. By `preserves`, each parent precedes its children and the children of a parent are strictly ordered by index. Yet two choices give opposite priorities in every copy of the same patch.

| Cost | Delay to $u\cdot0\cdot0\cdot0$ | Delay to $u\cdot1$ | Earlier |
|---|---:|---:|---|
| $1+c$ | 3 | 2 | $u\cdot1$ |
| $1+3c$ | 3 | 4 | $u\cdot0\cdot0\cdot0$ |

`narrow_ranked`, `wide_ranked`, `opposite` and `asymmetry` certify these comparisons. In addition every label-only additive clock ties $u\cdot c\cdot d$ and $u\cdot d\cdot c$ for distinct labels, although the nodes differ (`exchange_collision`). This is the rootless weighted counterpart of the loss of order in commutative path sums.

The examples compare incomparable branches. [Exchange of actual turns](GRID_COMMUTE.md) explains why transposing such neighboring operations in a word preserves its completed effect. The examples distinguish timestamps. Distinguishability by intermediate response measurements requires a separate test. They neither prove different completed responses nor derive a rate of repeated activation. A law retaining the whole previous word, a marked input, or a changing view has more data than the delays classified here.
