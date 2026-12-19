# What a local triple preserves in the neighboring star

[JoinedSupportDraft.lean](JoinedSupportDraft.lean) imports [JoinedStarDraft.lean](JoinedStarDraft.lean) and uses the same namespace `LocalStar.Rootless.JoinedStar.` The four projections and the ordered turns are defined in [JOIN.md](JOIN.md).

Write $K_j=P_{u\cdot j,3}$ for $j<2$. The second turn takes place at $v=u\cdot i$ with $D_1=K_i$. For every input $x$ and every sibling $j\ne i$, the exact statements `sibling_turn` and `sibling_triple` are

$$
K_jW_1x=K_jx,\qquad K_jT_1x=K_jx.
$$

The reason is geometric. All three summands of $E_1$ lie in $P_{v,9}$ by `upper_support` and `e1_support`. The arity-nine anchor at $v$ is used only as a containing sector. The native `LocalStar.Rootless.p3gp_sibling_disjoint` and disjoint reminimization give $K_jD_1=K_jE_1=0$ in `sibling_d1` and `sibling_e1`. After rebasing the two reflections to $u$, `second_formula` permits a direct computation. Each of the two reflections reverses the sibling reading. Their product preserves it.

Since $E_0=\sum_{j<2}K_j$, `e0_second_of_d1` yields the reverse implication in `shared_equivalence`,

$$
E_0T_1x=E_0x\quad\Longleftrightarrow\quad D_1T_1x=D_1x.
$$

The forward implication uses $D_1E_0=D_1$. The equivalence is pointwise. It does not assume that $T_1$ acts as the identity on the whole parent sector. The separate theorem `LocalStar.Rootless.ParentReturn.parent_return` in [ParentReturnDraft.lean](ParentReturnDraft.lean), transported by `second_rebase`, verifies the right side for every input at the stated resonance. The second triple therefore preserves the entire first child reading. This is compatible with the failure of simultaneous independent prescriptions exhibited in [JOIN.md](JOIN.md). An ordered product feeds one operation's output to the next.

All nine theorems compiled with Lean 4.35.0. Separate axiom queries returned `propext` and `Quot.sound` for each theorem.
