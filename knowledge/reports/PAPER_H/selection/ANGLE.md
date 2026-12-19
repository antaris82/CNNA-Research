# The ternary sibling triangle and the three-turn orbit

[SimplexAngleDraft.lean](SimplexAngleDraft.lean) · namespace `LocalStar.Rootless.SimplexAngle` · direct import [StarPeriodDraft](StarPeriodDraft.lean)

At one fixed Ω node take the resonant arities $(3,9)$, with parent projection $D$, the sum $E$ of its three admitted child projections and $W=(2D-I)(2E-I)$. The vectors $w_i$ are the actual ternary R249 evaluation modes at the empty word. All pairings below use the same named real energy completion. The native arity indices are one and seven.

## What the two triangles have in common

For different children $i,j$,

$$
\langle w_i,w_j\rangle=\langle w_i,Ww_i\rangle=-\tfrac12.
$$

In fact the three sibling vectors and the three successive orbit vectors $(w_i,Ww_i,W^2w_i)$ have the same Gram matrix. All diagonal entries equal one and all off-diagonal entries equal $-1/2$. This gives the usual unsigned angle of $120^\circ$ in each case. The Lean results are pairing identities and do not require a trigonometric angle convention.

Theorems `unit`, `sibling_angle` and `temporal_triangle` establish these claims. The sibling calculation uses `LocalStar.Rootless.ff_ew_sibling_visible_gram`. The time calculation uses the column representation of $w_i$ in the full visible span, `LocalStar.Rootless.StarResonance.active`, and the third return from `LocalStar.Rootless.StarPeriod.triple_visible`.

## Where they differ

The cross pairing tests whether one turn of the word carries the initial vector into a sibling direction. For $i\ne j$, `other_pairing` gives

$$
\langle w_j,Ww_i\rangle=\tfrac14 .
$$

Equality with $w_j$ would give one. More generally, `not_visible` and `second_not_visible` rule out equality of either intermediate orbit vector with **any** $D$-fixed vector. The proof compares the preserved total energy one with the projected energy $1/4$. Thus `same_angle_distinct_target` rules out interpreting the turn as the cyclic permutation of the visible children.

| Turns | Actual state | Parent reading | Energy outside the parent |
|---|---|---|---|
| 0 | $w_i$ | $w_i$ | $0$ |
| 1 | $b=Ww_i$ | $-w_i/2$ | $3/4$ |
| 2 | $c=W^2w_i$ | $-w_i/2$ | $3/4$ |
| 3 | $w_i$ | $w_i$ | $0$ |

The equality $c=(2D-I)b$ follows from the reflection order and the three-turn return. In particular $c-Dc=-(b-Db)$. Theorems `projection`, `visible_energy`, `hidden_energy`, `second`, `same_read`, `opposite_hidden`, `distinct_phases` and `third` give the table and the sign relation. The second hidden energy follows by pairing the negative vector with itself.

The parent cannot distinguish the two middle phases from its current vector even at exact precision. Their next parent readings differ. This is a deterministic ambiguity of one observation map. It establishes neither an absence of intervening global steps nor a mechanism selecting a measurement outcome.

Lean 4.35.0 compiled the isolated module with one thread. Module replay passed. The axiom query for the 25 public theorems returned no axioms for `arity_gap`, only `Quot.sound` for `half_scalar` and `quarter_scalar`, and both `propext` and `Quot.sound` for the remaining 22.
