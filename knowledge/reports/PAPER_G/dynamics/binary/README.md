# A global response derivation from one binary arm

CL-202 draft. [GGlobalClockDraft.lean](GGlobalClockDraft.lean) imports `GVacuumExtensionDraft`. Fix a pin and a legal outgoing site with **g.arity = 0**, the native binary branching case. The algebra is the full real R181 quotient of finite response expressions at this pin. A general response can move an arm vector outside the arm.

## Stabilization as an algebra equality

For the outgoing unit modes $X_j$, let $E_jx=B(X_j,x)X_j$ and $F_k=\sum_{j<k}jE_j$. Each $E_j$ is realized by a native block dyad. The prior theorem `ff_ray_expr_eventual_scalar` in `PHASE_III/Phase3_0172/GenesisLateralNormObstruction.lean` supplies eventual scalar action on a binary ray. Apply it to an expression $t$ and its star. For

$$
j\geq k(t)=\max(\operatorname{ffRayBound}(t),\operatorname{ffRayBound}(t^*)),
$$

both act by scalars on $X_j$. Adjointness and unit normalization identify the two scalars. Hence $E_j a=aE_j$ on the whole completion for $a=[t]$ (`clockCell_commutes`). Thus $[F_l,a]$ is constant for $l\geq k(t)$ (`clockBracket_stable`). Equal representatives agree at a shared cutoff. This proves well-defined descent by `Quot.lift`, with no choice of a preferred expression.

## Consequences

The map $\delta(a)=[F_{k(t)},a]$ takes values in R181. Using one common finite cutoff for each identity proves real linearity, Leibniz and $\delta(a^*)=-\delta(a)^*$. If $a$ realizes an arm operator $b$ on every arm vector, then $\delta(a)$ realizes $[N,b]$ there (`globalClock_arm`). The finite cuts act as the number operator on supported vectors and are positive on the whole completion.

With $\omega$ the vector state at $X_0$, every response satisfies

$$
\omega(\delta(a))=0,\qquad \omega(a^*\delta(a))\geq0.
$$

These follow from $F_kX_0=0$ and the positive form on $aX_0$. The derivation is nonzero because $\delta(\mathrm{swap})X_0=X_1$. This ground inequality makes no uniqueness assertion for global states.

The cutoff depends on the expression. The proof constructs a derivation directly, without defining an unbounded total number operator. The [classical integration](../GLOBAL.md) and [ternary countertest](../TERNARY.md) are separate analytical arguments. A physical scale remains open.

## Check

With the existing native dependencies and compiled import on `LEAN_PATH`, run `lean -j1 -o GGlobalClockDraft.olean GGlobalClockDraft.lean`. The isolated check and the [joint replay](../joint/README.md) cover the source hash and axioms for all five definitions and 21 theorems under Lean 4.35.0. Only `propext` and `Quot.sound` occur. This is an unsealed draft.
