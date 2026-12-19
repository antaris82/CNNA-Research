## Statement and scope

CL-209, claim 7ed3bee4c19349509665c8d1bacb1fcb. Source baseline fc9f953ed8ea5dc3fe90303660ec22eb60b44a93; isolated worktree 75d6f8fd43a48dee6d7eae4b00db7198846c9764, its event-only child. Keep the actual pin and child label when the view changes from arity p to p+1. A sector is a view of Ω, not physical growth of Ω. On the existing native named energy carrier use actual R249 base inputs and signed quarter-turn target vectors, and use the actual active-plane projections for both readings. Suppose the two ambient outputs have energy at most one and do not increase the distance between the two inputs. A single norm-nonincreasing evolution on the ambient carrier satisfies these assumptions. For p at least eight, both active-plane readings cannot equal their respective quarter-turn targets. Moreover both projected norm-errors cannot be at most 2⁻⁷. The finite theorem needs no model of time, positive-frequency selection, spacetime, or primitive generator family.

## Reuse and dependencies

ConsolidatedR87.MetricComplexRoot supplies the same-carrier norm metric and triangle inequality. Reuse ffO4ActiveProjection and ff_foil_adjacent_chart_pair, the native adjacent commutator and projection nesting; compare Paper H's RefinementOrderDraft for unnormalized orthogonal detail. The proof of the designated edge drop reuses the calculation from EdgeOrderDraft.lean with p mapped to the same fixed pin; there is no import of an unregistered draft. The prior sealed CL-213 result assumes the inter-view chart transfer; its follow-up only excludes primitive words with small alphabets. Neither restricts a general contractive evolution compressed to both actual active planes, which is the new comparison.

## Derivation and countercheck

For a target unit vector v and a projected read w of ambient output u, the equality of pairings with v gives E(v−u) ≤ 2‖v−w‖ if E(u)≤1. This follows by expanding the energy and applying the native Cauchy bound. Zero compressed error therefore forces exact agreement on the ambient carrier. Apply the triangle inequality across the two ambient outputs. The two actual signed targets are orthogonal units, with squared distance two. The two unit inputs lie near the same signed unit edge: their squared distances to it are 2/p and 2/(p+1), respectively. Thus for p≥8 the input distance is at most one. If both compressed norm-errors were at most 1/128, each ambient norm-error would be at most 1/8, forcing output-target distance at most 5/4, whose square is strictly below two. This is a kernel-checked rational comparison, not a numerically inferred separation. The formal conclusion is the negation of the conjunction of the two error bounds, not a decidable branch selecting which error exceeds it.

The sharper analytical comparison from Paper H uses its cross-view input overlap and gives at least (1−1/p)²/4 for one compressed error in the classical norm reading. The cross-view formula and this sharper constant are not verified by the candidate. The native proof uses only the individual edge distances and avoids assuming total order on the completed reals.

## Primary sources

Project Paper H, CLOCK.md §§2–3, rootless Ω response readouts and the actual R249 input/commutator formulas: https://github.com/antaris82/CNNA-Research/blob/fc9f953ed8ea5dc3fe90303660ec22eb60b44a93/knowledge/reports/PAPER_H/order/CLOCK.md . For comparison, D. Buchholz and R. Verch, Scaling Algebras and Renormalization Group in Algebraic Quantum Field Theory, Rev. Math. Phys. 7 (1995), 1195–1240, arXiv:hep-th/9501063: the construction starts with a local observable net and a spacetime action. Its scale-dependent observables do not imply that different embedded planes on one CNNA carrier are isometric restrictions of a common normalized rotation. No external theorem is needed for the finite compression inequality.

## Implementation and build evidence

CommonCompression.lean is unregistered. Lean 4.35.0: targeted dependency build from the exact reservation in an isolated worktree with copied cache (1123 jobs, cache replay permitted), followed by lake env lean on the candidate. Both exited 0; no warnings. Fourteen public endpoints were probed; only propext and Quot.sound. No native_decide, sorry, admit, Classical or new axiom. Full logs are bound by the normal claim/candidate workflow; no complete project build or independent candidate review is claimed.

## Result and remaining obligations

Partial CL-209: native exact and quantitative obstruction for the specified common normalized quarter-turn on the actual successive views, even after active-plane projection. CL-213 already covers the exact overlap and conditional clock limit. The broader question of other regional reads, differing relational calibration or a nonisometric reduced evolution remains within CL-209; spectral covariance and spacetime are not addressed. No duplicate child or proof claim was created.

## Integration and paper placement

Paper H, conditional common-time and construction-order comparison. On independent approval integrate the two-view test only with its unit targets and two-input contraction hypothesis. Keep the stronger analytical estimate explicitly separated from the dyadic native result.
