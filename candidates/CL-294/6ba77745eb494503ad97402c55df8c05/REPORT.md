# CL-294: A local bond pulse on Ω, finite drift and width observation

## Statement and scope

Claim 6ba77745eb494503ad97402c55df8c05. Claim basis 7673dc0f249ff5ae97ab49482afc8261ee79440e; replay source 9378bafa7686e3db20ae2101076f839ccfcc6ef4. Lean 4.35.0. A single prescribed neighbouring-bond rotation updates exactly that bond, leaves all other cells untouched, preserves the declared initial support when the bond is inside it, and preserves the native Ω energy pairing. Every supported post-pulse lattice read through the named horizon agrees exactly with the corresponding real Ω read; beyond the finite cone every read is zero. Two real copies implement the two quadratures of the analytical preparation.

## Reuse and dependencies

Pinned OmegaCellTreeN, TreeCellCoordinates, SixArm and JointStep supply the native rotation, channels and finite free evolution. FreeFlight already proves width divergence for the distinct age-transport model. Dispersion already derives the lattice first-moment limit and variance coefficient; they are independently recomputed, not presented as novel Lean endpoints. The new formal layer inserts a single local pulse before the existing window, proves the support condition from its two endpoints and verifies that the same energy pairing controls that entire trajectory. Added analytic results: explicit finite width error and finite onset of quadratic variance, and same-site opposite-angle equality at all ticks.

## Derivation and countercheck

Proof authors ChatGPT (stock native and analytic derivations) and Dot (Lean bond-to-orbit bridge, finite-width rate and reflection/parity counterchecks). Claude's review is not proof authorship. The original drift and variance coefficient are retained. A finite cone window reproduces all cell readings in the lattice calculation, not just a conical upper bound on propagation. The Fourier operator estimate controls the remaining finite-time error by O(1/n) at fixed mixing. The exact rational fixture includes no pulse, both angle signs, the reflected pulse, several rational mixings and all ticks in its tested horizon. It tests 6912 predicates, not 6912 independent experiments.

## Primary sources

Pinned repository primary derivations: relational_motion/analysis/dispersion.md, relational_motion/analysis/flight.md, and native relational_motion/src/OmegaCellTreeN.lean. The neighbouring-band work and clock comparison is already scoped separately under autonomous_collision/analysis/work.md and CL-298/CL-299. The new derivation is in FINITE-OBSERVATION.md. No external experimental or priority claim.

## Implementation and build evidence

LocalImpulse.lean adds the native endpoints. The stock proof modules are rebuilt, and the kernel checker and module-wide axiom probe include the new and four directly replayed stock modules. The probe is supplied as inert source text and never imported by the candidate. See replay.txt and support.tsv. Separate exact rational checks reproduce the finite comparisons without relying on floating-point rounding. The Fourier analysis is not native Lean.

## Result and remaining obligations

Partial. Positive linear asymptotic width rules out an independently localized fixed-width packet in the specified kicked family and its stated signed response readout. It does not exclude other Ω carriers, bound channels, or soliton mechanisms. Comparison gap m and low-band inverse curvature m/a differ at finite mixing. The kicked state's energy norm and mean square central difference are unchanged; these cannot identify work from drift. An explicit autonomous donor and recoil with a conserved rest parameter and a clock tied to its actual transfer are not proved by the pulse. Use the existing CL-298 and CL-299 tracks rather than opening duplicate obligations.

## Integration and paper placement

Paper H, local impulse and finite observation. Keep the Lean result native and state the Fourier estimate as analytical. Do not identify the signed lattice label, imposed timestep, or quasienergy with physical distance, time, or work. No production module or catalog source has been edited.
