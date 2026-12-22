# The same initial Ω preparation under two different post-collision rotations

CL-286 compares two actual sequences of named six-arm score observations at the same center, site, normalized bank (1,0), blank input and long observation window W. The coupling at each arity b is the same in both runs. The post-collision rotation differs.

- The native rotor gives a score difference converging to zero by the previously derived phase-uniform `SixArm.any_window`.
- The adjacent ratio is exactly the rotor at b+1 times the inverse rotor at b. The new `AdjacentBeat.actual_registers` theorem and `SixArm.snapshot` transfer the adjacent asymptotics to the two protected score readings at any specified site. Their limits are (1 ± 2/5)/2, so the signed difference tends to 2/5.

The module `AdjacentOmega` proves both limits in `same_preparation` and excludes equality of the two sequences using uniqueness of the limit in `distinct`. The latter claim allows coincidences at particular finite arities. These are simultaneous arity and long-window limits. They do not prove fixed-arity exclusivity, an intrinsic preference between the post-collision rotations, or an observed event. The comparison uses the precise orientation in `AdjacentBeat.comparison`.

The five public queries are included in the joint audit. The module imports only the adjacent-rotation derivation and the pre-existing unsealed `OmegaConsequences` support.
