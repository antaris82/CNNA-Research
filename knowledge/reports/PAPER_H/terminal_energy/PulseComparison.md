# Complete energy traces, a two-pulse lower bound and exact one-tick control

This unsealed ChatGPT study treats CL-284 together with the finite-input part of CL-283 and the one-tick cost relevant to CL-285. The source is `PulseComparison.lean`. It imports `SixArmBudget` and the existing `SameEnergy` study. All results hold for every specified six-arm site and center and every fixed native arity label. The collision uses the existing rotor with coefficients a and β, where a² + β² = 1. Energy means squared native norm. The score pair counts newly protected packets along the autonomous word.

## What the energy trace loses

The observable `energies` records at each tick the current active energy, the arriving energy and the energy of the fresh outgoing packet. `same_entire_history` proves equality as functions of the entire native index for the two existing three-packet preparations. The proof transfers the explicit initial three collisions to the actual Ω paths, derives the arriving-energy equality from the one-step balance, and proves that all subsequent active, incoming and fresh outgoing coordinates vanish. `joint_exterior_obstruction` combines this equality with the same initial active pair and empty protected tapes. At every horizon 3 + k both active pairs vanish. One history has scores (L,0) with L ≥ 2 and the other has (0,R) with R ≥ 2.

Thus even a function of the exact initial pair, initial protected tape and the entire three-component scalar energy trace cannot always return the plus score at 3 + k. The formal statement is `no_energy_only_rule`. A phase-sensitive observation can distinguish the preparations. Equality of scalar norms gives no equality of the complete initial Ω states.

## A floor after only two quiet arrivals

For a unit initial bank, assume just the first two arriving packets are zero. The initial older tape and later incoming packets are unrestricted. Write L and R for the actual protected scores after any horizon of at least two ticks. The theorem `protected_floors` gives

    0 < (a β³)² ≤ L R,     (a β³)² ≤ L,     (a β³)² ≤ R.

The first two emitted packets match the clean run. Their score product is bounded below by the squared oriented area using the existing two-tick identity. Each of the two scores at that time is at most 1 by the finite budget. This gives both individual floors. Nonnegative increments then propagate them regardless of later incoming energy. The bound depends on arity and is positive at each fixed arity. No uniform positive lower bound over growing arity is asserted.

## What a single prepared arrival changes

For a prescribed outgoing pair v and zero next bank, `unique_coordinates` and `pull_scaling` determine the exact active pair and arriving packet as (β v, a v). The forced squared costs are β²‖v‖² and a²‖v‖² by `unique_cost`. This is uniqueness of the two participating coordinates. Other Ω modes are outside this conclusion.

For any nonnegative l and r with l + r = 1, set

    A = √(2l),    D = √(2r),    v = ((A + D)/2, (A − D)/2).

Then v is a unit pair with scores (l,r). A one-entry preparation of total energy 1, strictly positive initial bank energy β², blank old tape and zero subsequent inlet realizes these scores permanently from tick one. The bank is zero thereafter. See `split_unit`, `release_later`, `all_one_tick_splits` and `finite_exact_tie`. The two extreme splits and exact half-half split are all included. The initial scalar energy triple is (β²,a²,1), and all later triples are zero, independently of the chosen split by `release_cost`, `release_zeros` and `release_same_history`. Here the initial bank direction can vary with the split. The preceding three-tick example keeps the initial pair itself fixed.

These preparations use controlled exterior data. They establish attainability and obstruction to reconstruction from energy alone. They supply no source-selection law, detector event, probability law or infinite-horizon minimum cost.

## Validation

Lean 4.35.0 compiled the module with warnings as errors. Leanchecker replay succeeded. All 25 public theorems were queried for dependencies. The axiom sets are subsets of propext and Quot.sound. These are isolated author checks using the existing native dependency cache. Independent review, candidate acceptance and production integration are separate.
