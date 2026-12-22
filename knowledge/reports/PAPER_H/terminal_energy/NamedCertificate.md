# A finite positive certificate without evaluating the total inlet energy

An unsealed ChatGPT supplement to the native SixArmDecision study for CL-283 and CL-288. The observable and dynamics are exactly those of that study.

For any named energy preparation X and prescribed unit rotor, use precision k and a finite prefix n at least one past the named tail depth ffTailNamedModulus(p,X,k). A certificate is a strict lead of one measured score over the other by more than

    |xₙ|² + 2⁻ᵏ.

The definition Certified mentions no total inlet energy or terminal score. The endpoint certificate_iff_apart proves existence of such a witness precisely when the two actual score limits are strictly apart.

**Soundness.** At and beyond this named cutoff, the full remaining inlet sum is bounded by the dyadic allowance. A lead above the larger conservative reserve survives every formal continuation consistent with the energy budget.

**Completeness for strict separation.** A nonzero signed terminal gap gives some strict exact-reserve lock. The strict comparison has a positive dyadic margin. Enlarge the reserve by that amount and advance to the maximum of the original horizon and the named cutoff. The winning account can only grow, so its strict enlarged-budget majority persists. The observed active energy is at most the exact remaining reserve. Thus the same horizon certifies the observable inequality.

Strict real comparison is a positive witness. No total binary classifier, least firing time, phase choice or single-event postulate is supplied. The bound uses the given name of the initial state, so practical access to the named precision data is an explicit requirement for evaluating any witness. Whether some certificate exists is invariant under a change of name because it is equivalent to terminal apartness.

Checked using Lean 4.35.0 with warnings as errors, leanchecker and the two public endpoint axiom probes.
