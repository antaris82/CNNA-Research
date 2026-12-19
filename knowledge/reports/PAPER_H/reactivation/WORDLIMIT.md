# Which strong limits can short words realize?

[WordLimitDraft.lean](WordLimitDraft.lean) imports [WordBoundDraft.lean](WordBoundDraft.lean) and [MaskLimitDraft.lean](MaskLimitDraft.lean). All declarations introduced here are under `LocalStar.Rootless.WordLimit.`

Fix the common pin $p$. At stage $j$, let $U_j$ be the actual composition `run p (ws j)` of $r_j$ star turns. Let $q_j=k(j)+2$ be a lower bound on their parent arities. These are the three hypotheses.

- `admissible` requires $k(j)\le n\le m$ for the indices of every letter $(u,n,m)$ in the word.
- `Growing` requires $k(j)$ eventually to exceed each given lower bound. It permits nonmonotone schedules.
- `Small` requires the rational cost $8r_j^2/q_j$ eventually to be at most each dyadic tolerance. This is the regime $r_j=o(\sqrt{q_j})$.

The roots can move, repeat, and appear in different orders. All estimates compare operators on one completed carrier. The hypotheses do not select a word.

## What survives on the completion?

Let $f_j(a)$ be the parity of the number of letters at node $a$. The comparison operator $S_j$ negates the edge coordinates whose parent has odd parity. For each fixed oriented edge, the geometric threshold of [WORD.md](WORD.md) is eventually met by `Growing`. The finite estimate then gives squared error at most $8r_j^2/q_j$. Both the word and the sign operator preserve the pairing. Thus `MaskLimit.approx` lifts the estimate by finite edge density. Theorem `near` proves

$$
\forall x,\qquad \|U_jx-S_jx\|^2\longrightarrow 0.
$$

The threshold can depend on the input. This is a strong comparison, with no claim of uniform convergence over the unit sphere.

For any **specified** function $g$ from Ω nodes to Boolean values, `criterion` gives

$$
U_j\longrightarrow \operatorname{flip}(g)\ \text{strongly}
\quad\Longleftrightarrow\quad
\forall a\ \exists t\ \forall j\ge t,\quad f_j(a)=g(a).
$$

For a strong limit $V$ of any form, `stable` forces the parity at each fixed node to be eventually constant. This conclusion supplies separate existential thresholds. The proof makes no global choice of a threshold function. Theorems `attained` and `involutive` give $V^2=I$ directly.

## Squaring and time division

By `double_cost` and `double_small`, repeating a word doubles its length and quadruples its cost. Its parity vanishes identically. Hence `square_sequence` proves $U_j^2\to I$ strongly even without convergence of $U_j$.

Theorem `half` says that $T=V^2$ must be the identity whenever the half-step $V$ is a strong limit in this regime. Theorem `divisible` quantifies this over any time label type. Assume each $T_t$ has a factorization $T_t=T_s\circ T_s$ with another member of the family, and that each member arises as a strong limit of admissible words satisfying the two asymptotic conditions. Then every $T_t$ is the identity. The proof needs neither a continuity axiom nor a generator. For a real one-parameter group the factorization uses $s=t/2$.

This rules out a nontrivial divisible evolution **within the stated regime**. At order $\sqrt{q_j}$ or above, the cost need not vanish. The proof gives no affirmative existence or selection result there.

All ten theorems compiled with Lean 4.35.0. Separate axiom queries returned subsets of `propext` and `Quot.sound`.
