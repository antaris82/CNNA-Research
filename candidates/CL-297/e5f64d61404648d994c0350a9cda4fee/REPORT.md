# CL-297: four-channel reflected product dynamics on Ω

## Statement and scope

Claim e5f64d61404648d994c0350a9cda4fee, claim basis 99b11258fd9092be10ed8ddd1594df176efacdbb, replay source 18d5a8a19a33d6ce777fb0ceebee323a1ec5fb7d. Lean 4.35.0. A native finite product-carrier construction, both relative parity sectors, exact half-lattice signed routing and two-factor coin on the actual completed Ω energy carrier, a representation-independent finite step and orbit, inverse, and explicit finite mass/moment envelope. Partial: Fourier scattering/moduli and physical intrinsic selection remain open.

## Reuse and dependencies

Reuse the stock r31PairIndex and its decoder theorem, PairedSeries parity encoding, TreeCellCoordinates and OmegaCellTreeN's actual Haar probes, rotation and pairing lemmas. Reuse the stock CollisionPhase conditional spectral invariant, the analytic bands.md and delay.md. The existing ContactTreeN is a different one-cell contact and does not already give the product carrier or both relative parity sectors. 37 paths in support.tsv are byte-identical at claim basis and replay source. No modification of prior sealed candidates or production.

## Derivation and countercheck

Proof authors ChatGPT (original product spectral model, native carrier/rotation study and analytical reflection/delay) and Dot (new native product mapping, actual gates, finite packet routing/isometry, step, parity, inverse, finite tail and normalized spectral links, independent exact and numeric tests). Claude's earlier notes are independent review, not authorship. ANALYSIS.md separates previously established conditional algebra, the new actual finite construction, analytical completion and quantitative tail estimates. checks.py distinguishes exact rational verification from floating comparison of stock spectral formulas. The supplied moment envelope is not an assertion of certified numerical Fourier integration.

## Primary sources

Pinned repository sources: Paper H autonomous_collision bands.md, delay.md and CollisionPhase; relational_motion JointStep, ModeClock, SixArm, TreeCellCoordinates, OmegaCellTreeN; native diagonal enumeration and named Ω Haar pairing/rotation laws. No external empirical claim.

## Implementation and build evidence

Ten new native modules: ProductPorts, ReflectedRouting, ProductPacket, ProductCoin, ProductStep, ProductGrid, ProductOrbit, ProductInverse, MomentTail, CollisionRead. Fresh isolated build of all pinned study dependencies and these modules; kernel checker and environment-wide constant axiom enumeration (including private/generated helpers) with standalone inert audit source. Source scan and exact tests supplied. See replay.txt and logs.

## Result and remaining obligations

Partial. The exact same-carrier finite autonomous *model* step now exists: two independent coin factors, both parity sectors on one Ω carrier, signed routing, unique boundary predecessor, representation independence and conserved pairings, exact readouts and finite inverse. Finite moment truncation has an explicit cross-scaled error bound, including both signed moment tails. The analytic continuation of the localized scattering proof and its time-moment estimates is checked under specified separation and smoothness. A constructive native infinite packet/asymptotic spectral proof with moduli, actual Ω geometric locality and autonomous selection of sector, contact and sign are not established. CL-298/299 remain dependent scientific problems. Existing CL-297 includes the remaining mathematical work; no duplicate obligation.

## Integration and paper placement

Paper D2 relative reflection, cross-reference Paper F elapsed clock and Paper H autonomous collision. Distinguish exact constructive model results, conditional spectral identities and analytic comparison. No production or catalogue changes.
