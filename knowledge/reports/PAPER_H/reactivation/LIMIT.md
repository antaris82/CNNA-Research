# A receding view and a returning interaction have different limits

[SignMaskDraft.lean](SignMaskDraft.lean) · [MaskLimitDraft.lean](MaskLimitDraft.lean) · [FrontierDraft.lean](FrontierDraft.lean) · [ReturnedHistoryDraft.lean](ReturnedHistoryDraft.lean)

Fix a pin $p$ and its named real Ω energy completion $H$. A stage selects a node $a_j$, an arity $q_j=b_j+2$ and a child arity $r_j=m_j+2\ge q_j$. All stages refer to the **same Ω**. The map $A_j$ rebases to $a_j$, applies one turn of the admitted finite child sum and parent, then rebases to $p$. We assume $b_j$ eventually exceeds every fixed bound. Neither depth nor the stage index is identified with proper time.

## On which coordinates is the action visible?

For a supplied node predicate $f$ with Boolean values, `SignMask.flip` multiplies the coordinate of the oriented edge $(u,c)$ by $(-1)^{f(u)}$. It is implemented as $2P-I$ with the existing named edge mask $P$ keeping the unmarked rows. Thus the comparison is an actual pairing-preserving map of $H$, including vectors with infinitely many nonzero coordinates and finite total energy. Two masks combine by exclusive or, and each map squares to the identity.

Write $R_u$ for the flip of the row at $u$. By the [exact root formula](ROOT.md), the [uniform estimate for all other roots](OTHER.md) and [finite edge density](LIFT.md), `Frontier.one` gives

$$
\forall x\in H,\qquad \|A_j x-R_{a_j}x\|^2\longrightarrow 0 .
$$

This is pointwise in the input, even when the selected node changes at each stage. A label just outside the view prevents convergence in operator norm for a fixed root. `MaskLimit.criterion` tests strong convergence to any **given** mask. For an arbitrary attained strong limit, `stable` forces each Boolean coordinate eventually to stabilize, since opposite edge images have squared separation four. `square_limit` proves involutivity without extracting limiting Boolean data from a proposition. See [mixed words](WORDLIMIT.md) for the corresponding time obstruction.

## Single operations tested on the same input

| Assumption on the roots | Consequence | Lean |
|---|---|---|
| One fixed node $u$ | Strong limit $R_u$ | `fixed_root` |
| Every fixed node is eventually absent | Strong limit $I$, and conversely | `identity_iff` |
| Each node is missed arbitrarily late | A strong limit exists exactly in the preceding case and equals $I$ | `limit_test` |
| Each node is visited arbitrarily late | There is no strong operator limit | `no_recurrent_limit`, `visits` |
| Monotone cofinal schedule in the R77 anchor order | The limit is $I$ even for arbitrary finite powers of each stage's single star | `monotone_identity` |

The order assumption matters. Covering each anchor arbitrarily late implies that every node is also missed arbitrarily late. Indeed an anchor covering the parent of $u$ cannot be rooted at $u$, because no descendant path leads back to that parent. With monotonicity the exclusion persists forever after the first such cover, for each fixed $u$. Cofinality and monotonicity also force growing arity. The uniform [off-root power bound](OTHER.md) then applies to *any* repetition count at the selected star, separately at each stage. For changing roots inside one word use the distinct hypotheses of [WORD.md](WORD.md).

## One history carried forward

Now impose $X_{j+1}=A_jX_j$. This uses the output of one step as the input of the next. All energies equal that of $X_0$ by `budget`. If $X_j\to Y$ strongly, then

$$
\|R_{a_j}Y-Y\|
\le \|R_{a_j}Y-A_jY\|+\|Y-X_j\|+\|X_{j+1}-Y\|
\longrightarrow0.
$$

Here the middle term uses the isometry of $A_j$. Only the **fixed** vector $Y$ needs the approximation theorem. The Lean proof `recurrent_fixed` uses two squared-distance estimates. At every root $u$ visited arbitrarily late this forces $R_uY=Y$. Theorem `lost_row` therefore makes **every** outgoing edge coordinate of $Y$ at $u$ zero. The statement concerns the putative limit, not a deletion of energy at individual steps.

If every root recurs, edge-coordinate extensionality gives $Y=0$. Strong convergence also preserves energy (`limit_budget`). Hence `iff_zero` and `example_iff` prove

$$
X_j\longrightarrow Y\text{ strongly}\quad\Longleftrightarrow\quad X_0=0\ \land\ Y=0
$$

for any such history, in particular on the [explicit repeated cover](VISITS.md). The converse uses pairing preservation and definiteness. The history here takes exactly one turn at each visit. Squaring operations, observing only regional projections, using a moving frame or changing the topology gives different tests.

The obstruction concerns relaxation of the full vector in norm. A nonstationary trajectory can still define a time evolution, and a stable regional record could coexist with it. Neither an exclusive detector outcome nor a physical scale follows from recurrence.
