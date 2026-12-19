# The sharp compromise for two prescribed responses

[ConflictCostDraft.lean](ConflictCostDraft.lean) · namespace `LocalStar.Rootless.ConflictCost` · direct import [ContrastMemoryDraft](../reactivation/ContrastMemoryDraft.lean)

Use the actual [joined triples](../selection/TICKS.md) $T=W_0^3$, $S=W_1^3$ at a fixed pin and one of its two admitted binary children. The comparison takes place in the same named real Ω energy completion. Denote the retained projection by $M=(T+S)/2$, the [contrast](../reactivation/MEMORY.md) by $C=(T-S)/2$, and the energy by $E(v)=\|v\|^2$. The preparation $x$ is fixed while the response $w$ varies.

## What must be paid for incompatible targets?

Given any two targets $a,b$, measure both errors by the same native squared norm. Theorems `same_offset`, `mean_offset` and `gap` translate the earlier energy identity for a mean and a contrast into

$$
\tfrac12 E(w-a)+\tfrac12 E(w-b)
=E\big(w-\tfrac12(a+b)\big)+E\big(\tfrac12(a-b)\big).
$$

Consequently the minimum equals $q_*=E((a-b)/2)$ and is attained only by $w_*=(a+b)/2$. For the actual targets $Tx,Sx$ this is precisely $F(x)=E(Cx)$ and $w_*=Mx$ by `full_gap` and `full_minimum`. Theorem `zero_iff` identifies $F(x)=0$ with $Tx=Sx$, equivalently joint stability by `JoinedMean.agrees`.

One can ask for the smallest **common tolerance** without first choosing a weighted objective. Theorems `midpoint`, `feasible` and `unique_fit` prove

$$
(\exists w,\ E(w-a)\le q\ \land\ E(w-b)\le q)\quad\Longleftrightarrow\quad q_*\le q .
$$

At the threshold $q_*$ the midpoint alone satisfies both inequalities. Indeed, each error there equals $q_*$. Any fit bounds their arithmetic mean by $q$, so the preceding identity gives both the obstruction and uniqueness. The proof does not choose which of two native reals is larger. The common tolerance treats the two demands symmetrically. Selecting this criterion as a physical law is a separate assumption.

## What does the shared sector see?

Write $P=D_1$ for the ternary read, a summand of $E_0$. The second triple has $PSx=Px$. Applying the argument to $PTx,PSx$ gives the sharp threshold $F_P(x)=E(PCx)$ and the unique optimal **read** $PMx$ by `shared_gap`, `shared_minimum` and `shared_minimax`. These equations compare both targets after projection to the same sector. They do not specify a unique ambient vector whose projection should be used.

For the [native unit probes](../selection/JOIN.md) the distinction is exact.

| Input | First triple | Second triple | $F$ | $F_P$ |
|---|---|---|---:|---:|
| $y$ | $-y$ | $y$ | 1 | 1 |
| $z$ | $z$ | $z$ | 0 | 0 |

Theorems `frustrated_unit`, `stable_unit` and `shared_units` give both rows. A fixed input can thus force a positive cost, yet even at unit energy the unrestricted preparation problem admits zero cost. The existence of such a compatible unit excludes a strictly positive lower bound over all unit inputs. The comparison involves two prescribed vector outputs. It provides no execution order, switching rate, outcome selection or proof of incompatibility of all parallel sections.

The 23 public theorems compiled under Lean 4.35.0 and passed module replay. The isolated theorem axiom queries used only `propext` and `Quot.sound`.
