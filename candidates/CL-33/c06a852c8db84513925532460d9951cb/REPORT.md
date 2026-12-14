# CL-33 / P29: fixed-ray form-null tests and singleton capacity

## Statement and scope

For every infinite child ray r at a native arity at least two, use its reversed chronological address at positive depth d=n+1 in the actual G701 cylinder test. That function is exactly one throughout the cylinder of r, while its squared form cost is at most 2/d. In any compatible real realization of the form, these tests converge to zero in form norm and rule out any estimate |f(r)|² ≤ C E1(f) on the represented domain. If the realization is a regular Dirichlet form and its cylinder lift preserves pointwise cylinder values and E1, its singleton 1-capacity is zero. No construction of that regular form or of an evaluation on arbitrary L² equivalence classes is implied. Claim c06a852c8db84513925532460d9951cb; base 5d983a6554f9a25e1b4a57471aecf2b936fb6a21.

## Reuse and dependencies

G700 constructs the finite mean-free test; Rootless_Global.G701HaarCylinderPointVariations supplies r184PointCylinder, r184PointCylinder_exact and r184PointCylinder_variational, including exact value and energy 1/d. Rootless_Global.G704HaarPointFormBound supplies r184PointTest_form_bound for the native weighted pair plus energy pair. The new native proof wires the existing test to one actual consistent ray and transports its norm budget to the cylinder code by the exact Eqv lemma. The classical comparison uses Bridge.RealEvaluation for rational evaluation and Mathlib for the product topology, almost-everywhere condition, limit and infimum. The G696 diagonal/off-diagonal Green formula is used as context for the independent arithmetic check, not as a new proof of capacity.

## Derivation and countercheck

At depth d the level function has exact value one on the ray cylinder, which is open in the product of discrete child alphabets. The squared form norm bound implies norm convergence as the square root of the bound also tends to zero. A bounded point read would force 1 ≤ C times a quantity tending to zero. For 1-capacity, the same test is at least one everywhere on an open neighborhood, hence almost everywhere there; the infimum of all admissible open-neighborhood costs is nonnegative and below every positive epsilon. The real-valued infimum used here is safe because the singleton admissible set is explicitly nonempty, its costs are finite real E1 values, and they are bounded below. In the exact rational check, the normalized Green profile is reconstructed from disjoint martingale levels: the value at common prefix k<d is (k−1/(q−1))/d while it is one at k=d. The check verifies the mean-zero ledger, squared norm and energy by weighted levels across 528 arity/depth pairs. The check does not substitute for the Lean transport or claim an independent verification of regularity.

## Primary sources

Z.-Q. Chen, Z.-M. Ma and M. Röckner, “Quasi-homeomorphisms of Dirichlet forms”, Nagoya Math. J. 136 (1994), 1–15, https://doi.org/10.1017/S0027763000024934. Publisher original inspected at §2, equations (2.4)–(2.5): the domain costs of open-neighborhood tests use E1, with an almost-everywhere lower bound; outer capacity takes the infimum over open supersets. The one-step definition in the candidate flattens those infima for the singleton with nonempty admissible family. No quasi-homeomorphism or process-theoretic result is used.

## Implementation and build evidence

FixedRayCapacity.lean; main endpoints address_depth, test_one, native_cost_bound, real_cost_bound, no_bounded_point_read, compatible_ray. The native evaluation and cost lemmas retain only propext and Quot.sound, and the classical bridge also uses Classical.choice. See build.log and axioms.log. Preliminary replays fixed a deprecated import and explicit coercion and scope between native and real numerals. Targeted isolated validation only; no full production build.

## Result and remaining obligations

Resolved as a conditional candidate, pending independent review and integration. The construction of a compatible regular boundary form is already the related CL-36 program; it is not assumed to be established and is not a new blocking child for this conditional statement. No other new proof obligation needed. The result is about 1-capacity of a boundary point, not capacity of a primitive tree vertex or physical readout failure.

## Integration and paper placement

Register the native ray/cylinder anchors in P29 and place the topological/capacity statement in the classical comparison bridge. Keep regularity and pointwise representative requirements visible in Paper E/D boundary discussions; no general continuum-limit or event-selection claim follows.
