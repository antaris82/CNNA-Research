# Native successor transport: a growing lower bound on wide primitive cuts

## Statement and scope

CR-dot-9ff1d87b698045a3964ee1f93d53bbbc (child of CL-213), new claim 815cb399cdce4d6c8cf9e820618d11da. Claim baseline f9f9d32cbafcfc1ea5eada042ae62221be04b801, isolated replay on its event-only child 84fdecc0a183091fc1cb4504e483c757391e63e6. Lean 4.35.0, native named Ω energy completion and the actual chronological primitive reflection fold p3psWord. Same pin and child label; no external re-encoding or supplied phase occurs in the competing word.

Write q for the actual arity of the **target** adjacent chart, so the first fresh edge has child index q and would require at least q+1 labels. Let k be the number of cuts in the competing word with arity strictly larger than q, at any roots and in any order. Such an arity makes admission possible; it does not assert that a particular cut includes the edge. For the incoming signed unit detail and prescribed target of ffFoilAdjacentTransport, the checked statements give
$$
\left|\operatorname{coord}_{e}(\operatorname{word}(x))\right|\le k\sqrt{\frac{8}{q+1}},\qquad
\left|\operatorname{coord}_{e}(\operatorname{target})\right|^2
=\frac{q(q-1)}{(q+1)^2(1-\lambda_q)}\ge\frac29,\qquad
\lambda_q=\frac{q-1}{q^3}.
$$
The absolute values are represented in Lean by a two-sided closed interval (Band). If the squared energy of the output error is at most ε², the native inequality is \(2\le9(k\sqrt{8/(q+1)}+\varepsilon)^2\). The exact-count theorem also supplies \((q+1)|\operatorname{coord}_{e}(\operatorname{target})|^2\le8k^2\). Combining the exact count bound and the uniform floor gives \(k\ge\sqrt{q+1}/6\) for any exact match. Even approximate execution with vanishing error requires a growing number of wide cuts. In particular any family with \(k=o(\sqrt q)\) has nonvanishing error. These last simplifications are direct consequences of the checked inequalities, not additional Lean asymptotic statements.

## Reuse and dependencies

The earlier sealed CR attempt, SuccessorSupport.lean, supplies the inactive-edge sign flip, selected fresh edge, and target read. It covered no wide cuts at all. The prior sealed CL-218 StarOverlapDraft.lean supplies the local edge projection and its exact coefficient. support.tsv lists both exact source paths and byte hashes. Reuse registered G555 orthogonal decomposition, G556 nested projections and omitted-edge vanishing, r61C_haarPair_cauchySchwarz, and r84C_sqrtR_square. Neither sealed dependency is edited. No new native audit module is registered. CL-231's newer draft WordBound concerns a *different* class: composite star turns, a fixed edge, and a common lower arity on every letter. The present result counts only potentially edge-admitting individual primitive cuts, allows narrow interleaving and arbitrary roots, and treats the moving fresh edge selected by the successor transport. CL-213's supplied chart transfer and CL-209's history comparison are not native synthesis of this map.

## Derivation and countercheck

For an admitted oriented edge, the same-arity sector at its parent lies inside the actual cut by selected-word reachability. At arity m the local projection of the edge unit has energy (1−1/m)², hence its complement in the actual cut has energy at most 2/m. The difference between the next signed coordinate and the current one is minus two times the pairing against that complement. Cauchy–Schwarz bounds the coordinate increment on a unit input by √(8/(q+1)), since actual admission implies m≥q+1. If the edge is omitted, its coordinate is merely negated. The proof does not assume a decidable existential test for membership across all depths: violating either closed inequality would make every finite admission witness impossible, and the omission identity then contradicts that violation. Cut-width comparison itself is a native finite decision.

The interval width therefore grows by at most one price per wide cut; each narrow reflection has exact zero cost for the absolute coordinate. The real square of the target read, multiplied by (1−λ_q), is the rational ratio q(q−1)/(q+1)² by the native angle normalization and exact fresh-edge scale. The lower bound 2/9 follows from \(9q(q-1)-2(q+1)^2=(q-2)(7q+1)\), sealed as a small proof-carrying polynomial certificate. Pairing with the unit edge gives the error-coordinate bound for arbitrary output differences. A useful finite-accuracy corollary is that k²≤(q+1)/144 forces squared error at least 1/18, because at most half the uniform target amplitude can enter that edge. The exact test script checks 4096 arities using Fraction and exact integer rounding; its two-dimensional rank-one check is a comparison fixture, not an Ω realization or primitive-word enumeration.

## Primary sources

CNNA native source declarations listed above, Paper H [CLOCK.md](https://github.com/antaris82/CNNA-Research/blob/f9f9d32cbafcfc1ea5eada042ae62221be04b801/knowledge/reports/PAPER_H/order/CLOCK.md) and TRANSPORT.md, plus the first sealed successor dossier. Classical context only: P. R. Halmos, “Two Subspaces,” Transactions of the American Mathematical Society 144 (1969), 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5), Theorem 2 at p. 385, checked in the [original-article transcription](https://paperzz.com/doc/8683378/two-subspaces). Its generic-position normal form does not supply these bounded-arity cut inclusions or an arity-dependent word count. The proof uses native projection and pairing identities, not the classical theorem.

## Implementation and build evidence

Run at the claim baseline in an isolated worktree. build.log lists the Lean version, targeted Lake dependency build, both temporary support compilations, four native module compilations and leanchecker replays. In each direct compile the local temporary import directory is prefixed to the output of lake env printenv LEAN_PATH. Compile the two support files first in the order in support.tsv, then SuccessorEdgeGeometry, SuccessorWordBudget, SuccessorTransportBound, SuccessorFreshScale. axioms.log records the newly submitted public declarations. No full-host build or independent verification is claimed. No Mathlib, new axiom, sorry, native_decide or classical decision principle in the candidate.

## Result and remaining obligations

Partial, but now rules out all fixed-budget or sub-square-root **wide-cut** schemes, not merely schemes that never widen. It does not show existence of a matching word when the budget is large, attainability of the lower bound on Ω, nor vanishing accumulated transport error for any explicit refining word family. Arbitrarily long words remain inside the original CR; no redundant child. This is a geometric resource bound in the Response energy norm, not a physical tick rate or selection principle.

## Integration and paper placement

Paper H, §3 of the construction-order supplement next to CL-213, after the fixed-label support result. Integrate the reusable edge projection and support lemma only from their corresponding independently reviewed sources. Keep wide-cut count, arity convention, and two-sided approximation interval explicit, and cite CL-231 as a complementary fixed-edge star-turn estimate, not the same theorem.

Final isolated replay exit 0: 1125 targeted dependency jobs, four candidate module builds and kernel replays, 41 public declarations with only propext and Quot.sound or subsets, zero warnings. Both supporting modules are pinned by SHA-256. All 4096 exact rational checks passed.
