# CL-237: Prospective conflict on the completed Ω Response carrier

## Statement and scope

Claim `e2add9f55f09427880e56edaa160974b`; pre-claim main `392543e2a9c50ef3430beaef506d9e5fa237d0a7`, isolated checkout at claim commit `aef227abb5deb717cbe622e61c28ab56e2a137cb`. Lean follows the pinned `lean-toolchain` (4.35.0). For every comparison pin and each admitted binary child of the *actual* joined 2→3→9 configuration, let U and V be its reversible single turns, M the mean of their third powers, C their half-difference, E the squared energy on the completed carrier, and J(x)=E(Cx). The candidate binds the four CL-237 tests: equal present data (Mx,E(x),J(x)) with opposite strict one-turn preferences, a positive tie, a hidden unit whose cost never decreases along any finite word, and invariance of any scalar universally nonincreasing under both turns. A supplementary obstruction rules out a finite clearing rule even when the word depends on the full initial state. The latter is not a claim about adding new operators or changing the carrier.

## Reuse and dependencies

The exact hash-bound support closure is in `support.tsv`. The construction is `LocalStar.Rootless.JoinedStar.W0/W1`, `JoinedMean.keep`, `ContrastMemory.C`, and `Alternate.execute`. Reuse `StrictChoice.prefers_parent/prefers_child/tie`, `EqualConflict.opposite/no_selector`, and `ConflictDynamics.maximal/no_release/blocked/no_common_descent`. CL-234 addressed future read equivalence, not a conflict-minimizing choice. CL-235/236 constrain compromise targets, not the selection of either reversible turn. CL-238 treats a different relaxation operator, not another proof for this word class. The four core tests were already present in unsealed drafts; the candidate does not reimplement those proofs.

## Derivation and countercheck

Proof authors: ChatGPT and Dot. ChatGPT authored the existing Paper H arguments, including `frustration/{StrictChoice,EqualConflict,ConflictDynamics}Draft.lean` at `48d61d2d044844c3ef486887dac4d04d940f2f2e` and the reused support identified by path and digest. Dot authored the new binding, strengthened endpoint statements, strict descent versus global monotonicity tests, controls and formal evidence. No independent approval is implied.

Use the orthogonal energy identity E(Mx)+J(x)=E(x). First, complementary witnesses have strictly positive prospective read after different turns; the exactly energy-balanced padding direction is invisible both now and after either turn. Positive cost ties therefore cannot be identified with agreement. The initial cost and the two successor costs all equal E(x) iff every word retains this maximal conflict. The all-word unit witness defeats even input-dependent finite choices. Each turn can genuinely lower J on its own witness, since it creates a positive retained-read energy, but its sixth power is the identity. A closed nonincreasing cycle forces equality; thus neither turn is universally nonincreasing for J, even when tested separately.

`control.py` is a separate exact-rational signed-permutation comparison, not a representation theorem for Ω. Two signed three-cycles with overlapping support give opposite choices. An independent sign mode gives the positive tie and blocks every tested word. The countercheck matches 1,024 unequal-or-equal input amplitude pairs after padding; it checks 1,023 words of lengths up to nine and explicit increases/decreases along both cycles. Universal quantification and actual-carrier identification come from Lean, not enumeration.

## Primary sources

I. Halperin, *The Product of Projection Operators*, Acta Sci. Math. (Szeged) 23 (1962), pp. 96–99, [original scan](https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf). Checked Theorem 1 (p. 96) and Section 3 (IV), pp. 97–98: products of orthogonal projections converge strongly under repeated fixed product; the fixed-space argument uses strict norm loss off the individual fixed spaces. It does not apply to the individual reversible energy-preserving turns here. The candidate concerns a distinct prospective cost and proves constancy under universal monotonicity by finite periodicity. Neither transfer nor novelty relative to Halperin is claimed.

## Implementation and build evidence

Direct imports: `EqualConflictDraft`, `ConflictDynamicsDraft`. The production-ready mathematical source is `ProspectiveConflict.lean`. Re-run in the isolated claim checkout using the pinned toolchain on PATH: `bash <candidate directory>/replay.txt`. This checks source digests, builds registered dependencies with Lake, compiles each support and candidate with Lean, independently reruns the candidate module through `leanchecker -v`, and emits the all-module axiom inventory with a temporary unregistered probe. `build.log` records subprocess output including the rational controls, `axioms.log` records every emitted constant (including private and generated ones). The probe is not part of the production graph.

## Result and remaining obligations

Solved at the scope of CL-237 in the isolated kernel run; awaiting independent review. This does not select a turn, prove that all individual preparations remain at maximal conflict, prohibit every extended-state relaxation, or give elapsed time, probabilities or detector events. No new blocking child: CL-238 already tracks the related change-of-update test; CL-239 and CL-240 track global/finite compatibility. Do not duplicate those entries.

## Integration and paper placement

Place under Paper H, frustration: one-turn decision and repeated-conflict sections, downchain of the existing actual joined Response and contrast-memory proofs. Integrate the exact pinned supports in dependency order, coalescing any byte-identical support already accepted elsewhere, and register the candidate only through the authenticated host gate and independent receipt. The effective carrier is the Ω Response energy completion; the result assigns no geometry or physical time to the bare tree.
