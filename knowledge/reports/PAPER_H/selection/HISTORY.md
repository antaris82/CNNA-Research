# Fixed preparations, later words and accumulated histories

[LateWordsDraft.lean](LateWordsDraft.lean) · [Outward stars](OUTWARD.md) · namespace `LocalStar.Rootless.LateWords`

Write $A_j$ for `p3dotOut j` and $P_j$ for the associated projection on a single named real Ω energy completion. The index $j$ is a construction stage. The actual arity is $j+2$. A late word at $j$ is any finite composition of the actual rebased star turns `out` with parameters $j\le n\le m$. Arbitrary repetitions, the empty word, different targets and different orders are allowed. The condition $j\le n$ prevents revisits to earlier stages. The case $n=m$ is included here, whereas the [resonance test](RETURN.md) requires strict increase.

## Arbitrary late words on a fixed state

For any $k<j$, every such word $U$ preserves the pairing and satisfies

$$
UP_k=P_k,\qquad P_k U=P_k.
$$

This is `earlier` with `old_read`, by closure under composition of the [two projection identities](OUTWARD.md). For $D(x,y)=\mathcal E(x-y)$ the proof of `uniform` uses

$$
D(x,Ux)\le 2D(x,P_k x)+2D(Ux,P_k x)=4D(x,P_k x).
$$

The native `p3dot_out_energy_modulus` gives the required $k$ at precision two steps finer. Consequently `all_late` states that for each fixed $x$ and precision there exists one threshold valid for every later word, independently of length. The theorem `strong` gives strong convergence $U_j x\to x$ for every selection of one late word per stage. The squared-distance estimate follows the native finite-cut proof used in [CompletionDynamicsDraft.lean](../local_global/CompletionDynamicsDraft.lean).

A diverging number of repetitions confined to the outward tail therefore cannot produce a nonidentity strong evolution on fixed vectors by rescaling the count. The threshold may depend on $x$. This theorem does not prove operator norm convergence. A moving test vector or an operation that repeatedly returns to an old region escapes this argument.

## A history carried forward from the beginning

The predicate `History` requires only that $X_{j+1}=U_j X_j$ for some word late at $j$ for each $j$. The words may vary. There is no supplied rule for their autonomous selection. The results `budget` and `record` give

$$
\mathcal E(X_n)=\mathcal E(X_0),\qquad
P_k X_n=P_k X_{k+1}\quad(n\ge k+1).
$$

The observation at $k$ can change through stage $k$ and then stays exactly constant. The same holds eventually for any fixed anchor by cofinality and nested projection. The value need not be the initial one. Applying the fixed-input theorem to the moving input $X_j$ would interchange quantifiers.

For a proposed $Y$ on the same carrier the native theorem `limit_iff` proves

$$
X_n\longrightarrow Y\ \text{strongly}
\quad\Longleftrightarrow\quad
\mathcal E(Y)=\mathcal E(X_0)
\ \land\ (\forall k,\ P_kY=P_k X_{k+1}).
$$

Necessity uses strong continuity of energy, contractivity of projections and eventual equality. For sufficiency, take $k$ with a small residual for $Y$. For $n>k$, $X_n$ and $Y$ have the same projection at $k$ and the same total energy. By the G555 Pythagorean identity their residual energies are equal. The estimate above with $Y$ and $X_n$ then proves convergence. This gives a test for a proposed representative, without assuming that any sequence of stabilized readings has one. Constructing a representative from names and a modulus is a separate [projective problem](../local_global/PROJECTIVE.md).

The two assertions distinguish **running a word at the receding frontier** from **retaining the past**. A protected early response is possible in the second protocol because later words respect it. The restriction to later stages is a premise of the protocol. It does not derive irreversibility, a choice among detector records or a Lorentz time.
