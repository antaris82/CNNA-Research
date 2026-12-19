# A change of operation can be more informative than a longer record

[SwitchDraft.lean](SwitchDraft.lean) · [DoubleDarkDraft.lean](DoubleDarkDraft.lean) · [AlternateDraft.lean](AlternateDraft.lean)

Use a fixed pair of [joined stars](../selection/JOIN.md) at the same pin and the same selected binary child throughout. Let $A=W_0$ be the individual parent turn and $B=W_1$ the child turn. Write $T=A^3$, $S=B^3$, $M=(T+S)/2$. The full state evolves without reset. The only observed vector is $Mx$. The sequence of applied turns is known.

## No amount of waiting with the child is enough

The [equal-energy pair](INTERLEAVE.md) $x_\pm=z\pm r$ is interchanged by $B$. Each observation is $z$. Consequently even the two entire sequences

$$
(MB^j x_+)_{j\ge0}=(MB^j x_-)_{j\ge0}
$$

coincide. For **every** specified $n$, $MAB^n x_+$ and $MAB^n x_-$ are different even up to sign. This is `Switch.no_prediction`. It rules out any function of the entire child-only record and total input energy that predicts the read after this switch, even allowing an overall real sign. The all-child record after $n$ here denotes the continuation *if* the same turn were kept. The predictor is given the entire counterfactual continuation, although two consecutive reads already determine that continuation. The two-read result for a fixed turn remains valid.

## Three reads that include both turns suffice

Suppose two preparations have equal reads at the start, after $A$, and after the next turn $B$. Then **for every common finite continuation** their reads agree. The same implication holds with the order $B$ then $A$. In symbols, for $U,V$ the two different turns in either order,

$$
Mx=My,\quad MUx=MUy,\quad MVUx=MVUy
\quad\Longrightarrow\quad
MPVUx=MPVUy
$$

for any word $P$ of the two turns, including the empty word. See `Alternate.parent_child` and `Alternate.child_parent`. In `execute` the head acts last. For a known strictly alternating experiment three consecutive vector readings determine all later readings. The previous witness with $n=1$ shows two cannot suffice uniformly over both starting orders. This is a uniqueness statement for actual records. It supplies no choice of a full representative and no executable inverse on arbitrary proposed data.

## Proof on the named carrier

Pass to the difference $k=x-y$. Let $J=2E_0-I$. On the kernel of $M$ we have $Tk=-Sk$. Every displacement of $T$ belongs to the range of $E_0$, while $E_0S=E_0$. Consequently $Tk=-Jk$ and $Sk=Jk$ by `DoubleDark.signs`.

Fix a turn $U$ with triple $F=U^3$. If $Mk=MUk=0$, the sign in $F=\pm J$ agrees at $k$ and $Uk$. Since $F$ commutes with $U$ and $UJU=J$ for either turn, we have $U^2k=k$, hence $Uk=Fk$. This is `DoubleDark.upper` or `DoubleDark.lower`. In particular $MU^2 k=0$.

The three initial equalities now imply that $h=Uk$ satisfies

$$
Mh=MAh=MBh=0.
$$

This intersection is `Alternate.Dark`. It is invariant under either turn. For example $Ah=Th=-Sh$, so $MBAh=-MSBh=-MBh=0$. Repeating $A$ gives zero by the preceding two-read argument. Interchanging the roles proves the other case. Induction over the continuation and the exact difference identities give the claimed result. No commutation of $A$ with $B$ is assumed.

## Consequence for measurement

A sequence can look stationary under all tests in one restricted protocol while retaining a detectable difference under another. Once both turns have been tested consecutively, future equality holds for that specific observation and that two-turn family. Distinct states can still have equal records. For example the earlier mode $y$ with $Ay=-y$, $By=y$, $My=0$ remains undetected. A unique record on a class of preparations does not select one outcome in an individual measurement. Neither the decision to change the operation nor a physical duration per turn has been derived.
