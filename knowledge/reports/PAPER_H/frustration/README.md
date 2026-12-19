# Paper H supplement · Frustration of overlapping responses

[Paper H](../README.md) · [Earlier switching tests](../reactivation/README.md) · [Joint verification](joint/README.md)

**What must agree, and for which preparations?** The [original hypothesis](https://github.com/antaris82/The_Relational_Spin-Closure_Hypothesis/blob/8608c22660a4673c90a76667b18f632385ad92d2/Supplementary/Relational_Spin_Closure_Hypothesis.pdf), section 5.1, equations (5.11)–(5.14), tests whether all loop transports admit a common future-unit fixed vector. Its weighted mismatch is a further choice. Here we retain the question of simultaneous satisfiability and change the objects to Ω response outputs. No identification of an energy vector with a Lorentz vector or of these turns with spacetime holonomies is assumed.

We use frustration to mean that the specified local demands have no common solution on the stated admissible set, although each is attainable separately. The common-minimizer formulation also occurs for local Hamiltonian terms in [Bravyi and Terhal](https://arxiv.org/abs/0806.1746). This comparison imports no Hamiltonian or spectral assumption. In particular, a nonzero cost at some preparation is insufficient for frustration over all preparations. An empty intersection need not yield a uniform positive lower bound.

## Review map

All six items are open obligations with unsealed native drafts. These are author checks, without candidate acceptance or paper release.

| Item | Scope | Source |
|---|---|---|
| CL-235 | [Full outputs](COST.md). Fixing the preparation can force a positive mismatch. Free unit preparations on the same pair can also agree. | [ConflictCost](ConflictCostDraft.lean) |
| CL-236 | [Regional requests](SHARED.md). The common read selects the mean on the overlap. Applying the mean on the sibling sector can be strictly worse. | [SharedConflict](SharedConflictDraft.lean) |
| CL-237 | [Choice](CHOICE.md) and [all finite words](DYNAMICS.md). Equal mean, energy and cost allow opposite strict decisions. A positive mismatch can persist under every word. | [StrictChoice](StrictChoiceDraft.lean) · [EqualConflict](EqualConflictDraft.lean) · [ConflictDynamics](ConflictDynamicsDraft.lean) |
| CL-238 | [Two floating centers](SCHUR.md). Fixed unequal means give a gap. Exact greedy coordinate relaxation then alternates. | [SchurConflict](SchurConflictDraft.lean) |
| CL-239 | [Growing arities](GLOBAL.md). Three turns on each side give opposite limiting signs on every shared outgoing row. Agreement for strongly convergent preparations forces zero limit. The squared limiting half-discrepancies recover the entire energy. | [GlobalConflict](GlobalConflictDraft.lean) |
| CL-240 | [Finite families](ESCAPE.md) and [escaping preparations](GLOBAL.md). Every finite family accepts a unit. The explicit witnesses converge weakly to zero. A class of global costs has no minimizing unit under the stated detection condition. The native energy lies outside this class. | [FiniteEscape](FiniteEscapeDraft.lean) · [EscapingAgreement](EscapingAgreementDraft.lean) |

## What survives the tests?

The fixed pair uses the two exact [resonances](../selection/README.md) at $2\to3\to9$. Increasing arity instead probes a proposed continuation of the three-turn reading. Even allowing coordinatewise asymptotic agreement fails for a fixed unit across all sites. The native total of limiting squared contrasts is one on the entire unit sphere, so that total gives no preference among units. Six turns below and three above remove this particular limiting discrepancy. The construction has yet to select a schedule.

The [rational check](controls/frustration.py) reuses the [finite Gram representation](../reactivation/controls/reactivation.py). On the matched pair in CL-237 the current costs are both $41/64$. The next costs in parent, child order are $(297/512,41/64)$ and $(41/64,143/256)$. These numbers are checks of that representation. The Lean arguments for strict preference use native pairings. The script also compares 128 input and output pairs and 192 two-center examples. It does not approximate the infinite limit.

A decisive further test is to derive from the construction a rule on the full preparation, including what happens at ties, and prove that its projected histories survive refinement with nonzero local excitation. The relaxation test supplies one conditional order. Its dissipative steps differ from the reversible response turns. Even a forced order would leave elapsed durations, Lorentz covariance, positive energy and a unique detector event to be established.
