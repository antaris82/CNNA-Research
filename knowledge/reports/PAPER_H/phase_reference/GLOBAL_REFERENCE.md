# An all-site fixed signed reference is excluded

[Native draft](GlobalReferenceDraft.lean) · [Local reference and relative record](RELATIVE_RECORD.md) · [Earlier exact cofinal obstruction](../frustration/GlobalConflictDraft.lean)

## 1. Quantifiers matter

On the same named energy completion anchored at any node $p$, let $W(a;n,m)$ be the existing native joined-star turn. It is an isometry, with code indices $n,m$ counting widths from two. Unlike the protected sibling result, now require *every* site $a$ and every equal-width turn $W(a;n,n)$, with arbitrarily large widths, to fix the same prepared vector $r$. Then
$$
(\forall a,n,\ W(a;n,n)r=r)\quad\Longrightarrow\quad r=0.
$$
This is `global_fixed_zero`. The proof specializes the existing `GlobalConflict.only_zero` to the identity cofinal index sequence and constant preparation $r$. All three widths in each earlier cube are equal. Both neighboring cube executions equal $r$ under the assumed common fixed-vector condition, so their shared native read agrees exactly. The earlier theorem then forces $r=0$. No assertion about a preferred schedule of these turns is used.

## 2. A reference interpreted as a universally preserved signed amplitude

Write $B$ for the native positive definite pairing. For a single isometry $W$ and arbitrary $r$, suppose $B(r,Wy)=B(r,y)$ for **every** $y$. Taking $y=r$ and using symmetry and isometry gives
$$
B(Wr-r,Wr-r)=B(r,r)-B(r,r)-B(r,r)+B(r,r)=0.
$$
Hence $Wr=r$, by definiteness (`fixed_of_read`). Applied at every site and all equal widths, this gives
$$
(\forall a,n,y,\ B(r,W(a;n,n)y)=B(r,y))\quad\Longrightarrow\quad r=0
$$
(`global_read_zero`). In particular no unit vector can furnish this universal signed linear read (`no_unit_ref`).

## 3. What is excluded, and what is not

The earlier protected sibling gives exact stability for a restricted active set; it is not a global fixed reference when every site and arbitrary equal widths may be tested. The all-site theorem rules out only a nonzero, exactly fixed vector or universally invariant signed amplitude with these quantifiers. It does not show that there is no moving reference which is transported jointly with the signal, no invariant ray up to phase, no nonlinear phase relation, no asymptotically compatible family of preparations, no state-dependent choice of schedule, or no physical time. Preservation of $B(r,y)$ with both vectors subjected to the same turn follows directly from isometry and is a strictly different condition. A dynamical reference that is available to regional measurements remains a viable open target.

This additional draft imports only `GlobalConflictDraft`. Its four theorems compile directly with Lean 4.35.0 using the existing native dependency chain; each reports only `propext` and `Quot.sound`.
