## Statement and scope

Revised partial answer to CL-72 / P90 on the actual named Ω Haar energy completion, via the pinned real comparison. Base 659a477d3120575ae5064902e87fef5e471e3824, claim 18203a69f65f41708fa208fa6ab8cdc8. For any primitive cut word and target cut Q, the increase in visible norm is bounded by the sum of the actual commutator errors along the trajectory. Each noncrossed letter has weight zero; either orientation of an R249 crossed letter admits weight 2 sqrt(λ(1−λ)), with its actual crossing-plane eigenvalue λ. For any admissible per-letter bounds and total B, an initially dark difference retains at most B² times its original energy at the target. For equal-gain readouts of the actual paired preparations this gives at most B² times the ambient optimal visible energy. For approximate outputs at the optimal gain the sum of their norm errors is at least (1−B) times the norm of the preparation difference. These estimates are nontrivial when B<1; they do not assert that B≥1 suffices for synthesis.

## Reuse and dependencies

Carries the byte-identical `AmbientIsometry.lean`, `ActualBank.lean`, and `PrimitiveGap.lean` from the sealed previous attempt 4b4b0a862506400ea3f558cf1252ba8b, which proved ambient optimality and the single-cross 8/9 bound. The actual input distances and target overlap use `ffWordReadyInput`, `ffWordNativeProduct`, `ff_wd_native_pair` and the established bank lemmas. Registered `p3psWord`, `p3ps_cut_pair`, and `p3ps_commutes_reflection` handle primitive words and zero weights. `r252_C_from_J`, `r252_J_pair_support`, the support projection laws, and `p3b_projection_contraction` give the genuine R249 weight, with both crossing orientations. CL-48 bounds a single initially dark crossing; it cannot be iterated naively on the generally visible intermediate vectors. Previous primitive silence tests are exact vanishing tests, not quantitative bounds for nonzero crossings.

## Derivation and countercheck

At a letter R, split the projected output as R(Qx) plus (QR−RQ)x. By its isometry and the pairing triangle inequality, that step cannot increase the projected norm by more than the length of its commutator error. For reflection R=2P−I, this error is twice [Q,P] evaluated on the current input. The R249 normalized skew map is isometric on its support and contracts the whole carrier; its exact scalar prefactor squared is λ(1−λ). Under repeated letters, norms of the evolving difference stay constant while the bounds add on the norm scale, not the energy scale. The approximate claim uses two triangle inequalities, so the two output errors may be adversarial and need not be orthogonal. No reset-to-dark argument is used.

For the concrete two-letter control, take the base cuts of arity four at a root and its first child, and the arity-five target one more first-child edge down. The common target sees both as crossed cuts; the two depths are one and two. Their eigenvalues are 3/64 and 51/1024. Both weights are bounded above by 9/20, giving at most 81/100 of initially dark energy visible after both letters. This is a conservative certificate, not an optimal constant. The exact rational control script also checks 625 two-dimensional comparison instances; those supplement but do not replace the carrier proof.

## Primary sources

A. Chefles and S. M. Barnett, “Quantum state separation, unambiguous discrimination and exact cloning,” J. Phys. A 31 (1998), 10097, DOI [10.1088/0305-4470/31/50/007](https://doi.org/10.1088/0305-4470/31/50/007). Rechecked the [original](https://arxiv.org/abs/quant-ph/9808018) and the overlap/success comparison used in the earlier attempt. The earlier overlap bound concerns freely selected operations, not words in Ω primitive reflections. The new estimate follows from the actual crossed-cut geometry and a sum of commutator norms; no quantum measurement postulate is imported.

## Implementation and build evidence

The original three comparison modules are reused unmodified. MultiCross.lean derives the trajectory and weight estimates, the exact and approximate gain bounds, and the native preparation binding. WeakCross.lean checks the concrete fork-depth pair by evaluating the native rational constants in the comparison. See replay.txt, build.log and axioms.log. No native production dependency is added or changed.

## Result and remaining obligations

Partial. Words with total weight below one cannot reach optimal gain, even approximately if kept uniformly below one; this covers genuinely multi-crossed words, not only one crossing. When the total reaches one the estimate gives no exclusion, and neither a general obstruction nor a primitive construction is proved for this unrestricted regime. The existence of such words or their approximants with the required common flag is the remaining part of CL-72, not a new Changelist entry.

## Integration and paper placement

This remains an isolated classical comparison result for the P90 control question, not a proof of an event-selection law or a probability interpretation. Keep the distinction between ambient attainability, primitive-word restrictions, and saturation in an unrestricted word class.
