# The minimal three-cut switched Ω block, and a fourth-cut obstruction

Isolated native draft. Pinned base be7209f7ee5cca0c9d8a560cf5bade447dc237e8, tree 26c69ff45a9d6537f4a20778650c673cc52ad3b8. The observed successor 9a30ee47e3fc96bd42a57d17998ec3588457abd1 changes catalogue/events, not Lean sources. No repository write, claim, seal, catalogue registration or independent review. This package includes the unchanged previous SwitchPhaseDraft.lean as a dependency (not a new contribution).

## Lean results

The two marked sibling cuts i,j and base cut Q act on the actual named Ω Haar carrier. Take e_i,e_j their visible chart modes, v=e_i−e_j, u=P_i v, and t=P_j v. Use existing CL21Span, with four generators [e_i,e_j,u,t].

- ff_switch_block_child_table and ff_switch_block_project_closed compute the actual generator images and prove invariance for each of the three cut projections. In particular P_i e_i and P_i e_j lie on the u line; both images under P_j lie on the t line. This uses equality after Q plus the energy definiteness argument on the actual child projection, not an assumed matrix model.
- ff_switch_block_words_closed proves invariance for **every** finite ordered reflection word over the same three cuts, including repetitions, arbitrary schedules and the empty word.
- ff_switch_block_minimal proves every real-linear predicate stable under the three reflections and containing v contains this entire block. The reconstruction uses P_a=(Id+R_a)/2 for this repository's convention R_a=2P_a−Id. This is minimality of a real linear span, not word reachability of each state.
- ff_switch_block_reads_no_forcing proves that equality of the four fixed paired reads on two arbitrary ambient states implies equality after every allowed word. Thus arbitrary switching inside this alphabet does not allow unobserved coordinates to drive the four read channels. This is a mathematical linear read, not a simultaneous quantum measurement.
- ff_switch_block_third_cut_breaks gives an explicit escape state w=e_i+e_j when a fourth cut (a third sibling distinct from i,j) is allowed, P≥4. The separating test is z=d(e_i+e_j)−(1+d)e_m with d=−1/(P−1). Its paired read vanishes on all four generators but is nonzero after the extra sibling reflection of w. This is a kernel-checked counterexample, not leakage inferred by numerical threshold.

## Analytical scope and next target

The generating list has dimension four for P>2 by its Gram form. Indeed the visible metric G has diagonal 1 and off-diagonal d, the child pair metric is λP/(P−1) times identity, and the cross block is λG diag(1,−1), λ=1/P². The Schur complement has positive eigenvalues λP/(P−1)·(1−λ) and λP/(P−1)·(1−μ), μ=(P−2)/P³. Thus the four generators are independent. This determinant/positivity proof is analytical here; the native statements use CL21Span and do not claim a formal dimension theorem.

The positive theorem is intrinsically alphabet-specific. An analytical generalization suggests a block of dimension 2m for m<P marked sibling cuts plus base, and 2P−1 when all P siblings are marked: there are m nonzero orthogonal projected lines; the visible Gram rank is m, or P−1 at full marking. The intersection with their sum is zero because the visible compression has eigenvalues λ and μ strictly less than one on its nondegenerate part. This also suggests a different third-sibling countertest at P=3: test the third projected line, not the base-visible Gram probe, which degenerates there. These are subsequent proof targets and not Lean claims. A jointly supported single geometrical region, an environment model, and a detector event law remain open.

## Replay

check.sh builds the registered dependencies, elaborates both isolated drafts and enumerates all private, generated and public constants with an external audit driver. The exact rational controls check arbitrary switched words of a bounded length in the independently assembled Gram model; they do not replace the Lean proof.

## Executed replay

Lean 4.35.0; dependency build 1144 jobs; both isolated modules exit 0 without warnings. Audit: 128 constants across both modules, all within propext and Quot.sound. Exact controls: 6318 switched words and 78 arity/Gram checks.
