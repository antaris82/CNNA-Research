# Larger views protect a component of the old reference

[RiseWriteDraft.lean](RiseWriteDraft.lean) · [Third-site sign change](THIRD_WRITE.md) · [Native word convention](../reactivation/WORD.md)

Use the same $p,v,w,z$. Allow an arbitrary finite word $T$ at these three sites, each letter using widths $n,m$ with $3\le n\le m$ in actual arities. Widths, order, number of switches and number of repetitions are unrestricted subject to this lower bound. In particular the result applies to all interleavings of the middle turn $(3,9)$ and the third turn $(9,L)$ for $L\ge9$. It **does not** include the upper turn $(2,3)$ or any third turn returning to width two.

## Native bound

Let $b$ be the sum of the two width-three child projections at the first two children of $w$ applied to $z$. Rebasing to $p$ is understood. This is the child sum at $w$ for the pair $(2,3)$. By [compression](../local_global/StarCompressionDraft.lean), its idempotence and the binary resonance value,
$$
\langle b,z\rangle=\langle b,b\rangle=1/4 .
$$
This is `reserve_pair`. Both component cuts are inside the two reflection spaces of every admitted turn. Each source is a strict ancestor of those cuts, every path label is admitted and the entire ternary sector fits the widths. Thus $Tb=b$ by `higher_fixed`, `path`, `reserve_fixed` and `retained`. Every input satisfies $\langle b,Tx\rangle=\langle b,x\rangle$ by `read`.

In particular $\langle b,Tz+z\rangle=1/2$. Expanding $\|Tz+z-2b\|^2\ge0$ yields the following native uniform separation (`distance`).
$$
\|Tz+z\|^2\ge1 .
$$
This excludes exact reversal of $z$ and even norm approximation to that output. Since $x_{00}+x_{11}=2z$, no common word can reproduce the sign-changing third operation on the four inputs (`no_write`). The Lean code uses width indices, so index one means arity three.

## A separate analytical strengthening for individually chosen words

In the [real edge realization](../transport/MIX.md), $b$ is orthogonal to both $R$ and $Q$. For $R$ this follows from the vanishing ternary projection at $v$ (`Interleave.hidden_shared`) since the two ternary child sectors defining $b$ lie inside that projection. For $Q$ exchange the two child subtrees 0 and 1 at $w$. This is an isometry fixing the pin, and it negates $z$ while permuting the two projections, so it negates $b$. The upper binary contrast $X$ at $p$ is invariant, since its drops depend only on the first branch and the generation and this permutation preserves its admitted binary subtree. The ternary projection at $v$ and the upper child sum commute with the permutation because their admitted subtrees and balance equations are preserved. Thus $Q=2D_1X-E_0X$ from [ReverseRead](../reactivation/ReverseReadDraft.lean) is invariant. Pairing the odd and invariant vectors gives zero.

Consequently $\langle b,x_{ab}\rangle=1/4$ and $\langle b,Cx_{ab}\rangle=-1/4$. For **each** of the four inputs and **each** allowed word, even if selected by inspecting that input,
$$
\|Tx_{ab}-Cx_{ab}\|^2\ge1
$$
by the same expansion. For normalized inputs in the earlier Gram realization the squared gap is at least $4/7$. These are signed vector bounds. A word giving only the same detector labels, a map defined up to phase or a word using a forbidden smaller width would require a separate test. This extension uses the subtree symmetry argument and has no additional Lean certificate.
