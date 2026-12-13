## Statement and scope

CL-61. The native cast `TField.natCast : TreeN → K` is injective for `TField K` without any order comparison. More generally, let $f$ be the existing recursive `natCastWith z u add`, with $f(0)=z$ and $f(n+1)=\operatorname{add}(u,f(n))$. If the map $a\mapsto\operatorname{add}(u,a)$ is injective, then
$$
f\text{ injective}\quad\Longleftrightarrow\quad\forall n,\ f(n+1)\ne z.
$$
This formulation needs no ambient algebraic order or multiplication. Native base commit `f75d4516fbbd958fb6df8678d25b0a91f29cb07c`.

## Reuse and dependencies

Single import `TreeNumbers.FieldInterface` supplies `natCastWith`, `TField.charZero` and additive cancellation from `TreeNumbers.AlgebraInterface`. The existing `TOField.natCast_injective` in `TreeAnalysis.OrderedField` compares the paths and uses order preservation and strict inequalities. It is not imported or used here. The candidate adds no independent cast, induction axiom or field instance.

## Derivation and countercheck

In the reverse implication, strip one edge from each nonempty path. Injectivity of the successor action makes the two predecessor images equal. If only one path is nonempty, its image is unequal to the root's by hypothesis. This is structural induction on unary lists, using the fact that their letters have only one constructor. The other implication follows because a successor path cannot equal the empty path. The native specialization substitutes addition by one and the existing characteristic-zero field. As a checked counterexample to dropping cancellation, `Bool.or` with base false and increment true sends every nonempty path to true: no positive path maps to false, but the one- and two-edge paths have equal images.

## Primary sources

Richard Dedekind, *Was sind und was sollen die Zahlen?* (1888), [English translation excerpt, Theorem 126](https://tildesites.geneseo.edu/~johannes/dedekind.pdf#page=3), supplies the historical recurrence pattern in an arbitrary target. The modern [Mathlib 4.35.0 source, `Mathlib/Algebra/CharZero/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Algebra/CharZero/Defs.lean) explicitly uses cast injectivity as `CharZero`, gives the analogous cancellation proof in `charZero_of_inj_zero`, and notes the absorbing two-element example. CNNA instead starts with nonvanishing successor casts; the candidate relates the two interfaces on the actual unary-path carrier, isolating the successor action alone. No novelty over the classical arithmetic fact or the known Boolean example is claimed. Mathlib is a comparison, not a dependency.

## Implementation and build evidence

`OrderFreeNatCast.lean` introduces `natCastWith_injective_iff_succ_ne_zero`, `natCastWith_nonzero_without_cancel_counterexample`, and `TField.natCast_injective_orderFree`. Lean 4.35.0; `lake build +TreeNumbers.FieldInterface` (7 jobs), isolated `lake env lean`, and the exact source with three appended `#print axioms` probes all exited zero. Logs contain commands and outputs. No preexisting production source, Lake configuration, or registered audit is altered.

## Result and remaining obligations

Requested order-free injection proved in isolation, together with the abstract equivalence and boundary example. No linked child obligation. Independent review and integration remain pending.

## Integration and paper placement

Part F0 (foundations of native arithmetic). Put the generic lemma beside `natCastWith` and the specialization in `TField`, or attach a thin dependent native module. If desired, later delegate the existing ordered theorem to the new endpoint after checking downstream proof identities; this candidate does not change it.
