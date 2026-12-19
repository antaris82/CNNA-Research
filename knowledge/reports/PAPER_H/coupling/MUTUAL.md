# Two responses can switch each other off or sustain a three-cycle

[Native draft](MutualReadDraft.lean) · [Rational control](mutual.py) · [Prior strict choices](../frustration/CHOICE.md)

The same two tests and the same two commuting three-turn blocks give different dynamics depending on **when the second decision is made**. On a four-state subset of the native completion, reading both tests before either block brings every preparation to rest within two rounds. Evaluating the second test after the first action gives an exact cycle of three sweeps away from rest. The result holds for either polarity of each responsive binary test.

## A single preparation with both directions active

Fix any base and either admitted binary child of the joined $2\to3\to9$ pair. Write $U,V$ for the upper and lower single turns, $T=U^3$, $S=V^3$, $M=(T+S)/2$, $C=(T-S)/2$ and $E(x)=B(x,x)$. Take the common unit $z$ from JoinedStar, the packet $R$ from Interleave.lost and the residual $Q$ from ReverseRead.lost. For bits $a,b$ write $s_a=2a-1$ and set

$$
x_{ab}=z+s_a R+s_b Q,\qquad u=MUR,\qquad v=MVQ .
$$

All four preparations have identical $Mx=z$, energy and $E(Cx)$ (`same_mean`, `same_energy`, `same_cost`). Nevertheless

$$
MUx_{ab}=z+s_a u,\qquad MVx_{ab}=z+s_b v,
\qquad T x_{ab}=x_{a,1-b},\qquad S x_{ab}=x_{1-a,b}.
$$

Thus an upper block changes the lower preview and preserves its own. A lower block does the converse. The previews evaluate candidate one-turn outputs on the same input without executing either candidate. The executed actions are whole blocks. No monitoring during a block is assumed.

Both $u,v$ have positive energy and are orthogonal to $z$. For $w=u,v$ choose a fixed test vector $h_w=E(w)z+w$. Then

$$
B(h_u,MUx_{ab})^2=4aE(u)^2,\qquad
B(h_v,MVx_{ab})^2=4bE(v)^2 .
$$

These squared reads distinguish all four preparations (`channels`, `on_off`, `identifiable`). Both are positive at $x_{11}$. The reference component matters. Squaring a bare signed component alone would erase this distinction. These are unnormalized test values. The test vectors and use of previews are experimental choices. Physical implementation by a regional detector has yet to be established.

## How timing changes the conclusion

Let the upper test depend only on $MUx$ and the lower only on $MVx$. Each must produce opposite binary decisions on its two possible values. Thus its decision is $a\oplus c$ or $b\oplus d$, respectively, for fixed bits $c,d$, with $\oplus$ addition modulo two. Positive squared read corresponds to $c=d=0$ (`positive_controls`). Each affirmative decision requests its own three-turn block.

* **One shared evaluation.** Decide both requests from $x$ and execute all requested blocks. Their order is irrelevant by [SharedTicks.competition](../selection/SharedTicksDraft.lean). In coordinates $A=a\oplus c$, $B'=b\oplus d$ the update is $(A,B')\mapsto (A\oplus B',A\oplus B')$. Its square sends every input to $(0,0)$ and the resulting state $x_{cd}$ stays fixed (`round_iff`, `two_rounds`, `at_rest`).
* **Sequential evaluation.** Decide and execute the upper request first. Use the resulting preparation for the lower decision. The update becomes $(A,B')\mapsto(B',A\oplus B')$. Its square is the reverse sweep, its cube is the identity and its only fixed preparation is $x_{cd}$ (`double_sweep`, `three_sweeps`, `only_fixed`). The remaining preparations visit $(1,0)\to(0,1)\to(1,1)\to(1,0)$.

The [finite Gram calculation](../reactivation/controls/reactivation.py) reused by [mutual.py](mutual.py) checks all sixteen preparation and polarity combinations by applying the matrices and evaluating the probes. It gives $E(x)=7/4$, $E(Cx)=3/4$, $E(u)=31/512$ and $E(v)=21/256$. These numerical identities are controls separate from the native symbolic arguments.

The simultaneous update merges distinct preparations even though each individual block is reversible. The sequential update permutes them. Neither experiment derives the choice of decision times, a regional restriction of a global linear flow, a selection of outcomes or an elapsed duration. The three-cycle counts sweeps. It is an algebraic consequence of two coupled binary decisions and does not establish an intrinsic three-tick clock.
