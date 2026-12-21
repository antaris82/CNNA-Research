# CL-241: Mixed-width response orbit on actual Omega edges

## Statement and scope

Claim `484ef70bb8d24c5abc953a46e9a026a3`; canonical claim source
`f04e3e81608f60b409391314fd0316233e252f98`; replayed catalogue base
`2a715c2a3495aa34b7fbce52966cab082921e9e3`. Native Lean 4.35.0.
The variables name points and oriented edges on the completed Omega energy carrier.
The turn is the registered pair of reflections `StarCompression.turn`, not a matrix
substitute. The initial state is the actual parent turn of its selected binary edge
unit, rebased to its child. The parent comparison width is arbitrary.

For nested widths, the mixed radial Gram coefficient is inverse wider branching minus
one, with zero across distinct first branches. The actual sum of child projections and
the actual parent projection act as stated in `actualProjectionPlane`. The latter
uses the difference of the two narrower and broader radial tails, not just equality
of finite row readings. Both projections and the turn are bound to closed-carrier
vectors before obtaining the two-dimensional balanced formula.

For a nonconstant balanced contrast the first row equalizes after one native turn
iff four times the overlap gain is one. The criterion remains exact with a fixed
common offset, a uniform row component and a nonzero contrast multiplier.
For the actual selected-edge preparation with a strictly narrower parent and
nested lower widths, `preparedStrictArityEqualization` proves that first-row
equalization holds iff the three arities are exactly (2,3,9). For that triple,
`preparedOrbitThreeSix`, `actualFreshReadZeroThreeSix` and
`preparedThreeReturnsRowNotState` show that the entire first row returns after three,
a specified actual deeper edge has signed read 2/27 rather than zero, and the
whole state returns after six. The coefficient is represented natively as
`(one + one) / (three * (three * three))`, not as a host rational exponent.

## Reuse and dependencies

The earlier sealed CL-241 attempt provides the selected-depth transfer and return
baseline and is not changed. The new draft uses G520 nested projection, the
Phase3_0087 radial tail, the Phase3_0134 root shell, and the existing Phase3_0220
CL-218 projection/turn. It reuses CL-219's registered exact arity test via
`adjacentGainMatchesRegisteredGain` and `resonant_iff_admitted` rather than implementing
a second arity enumeration. The existing four-coordinate calculation is not the
proof of the new statements. See support.tsv for the pinned files.

## Derivation and countercheck

Proof authors: ChatGPT and Dot. The registered analytical derivation, preparation and
fixture design in `knowledge/reports/PAPER_H/transport/FINITE.md` are ChatGPT's contribution
(file last-change revision `8fd28ca336054c29e58442364dd0cd575352051b`). Dot's contribution is
the native closed-carrier proof: exact mixed Gram and projection formulas, actual
prepared cone plus fixed complement, generic extension of selected labels,
balanced/uniform/fixed decomposition, signed return and projection/coordinate audits.
The strict first step guarantees a nonconstant contrast; its nonzero multiplier
is proved from the displayed native rational weights, not assumed.

The balanced contrast returns after three while the uniform term has a two-turn
return. The fixed complement includes the entering edge. The three-turn difference
is one third times the uniform mixed radial gap. Its first row is zero and its
deeper-edge coordinate is one third times (one third minus one ninth).
The canonical Python companion to FINITE.md was separately rerun: 63 strictly
increasing arity triples at seven counts, 441 exact rational fixtures, exit zero.
Those fixtures check the finite algebraic model; they are not Lean evidence.

## Primary sources

Project primary derivation: FINITE.md and its exact-arithmetic companion checks.py,
at the source hashes in support.tsv. The kernel dependencies are the registered
Lean source modules indicated above, not external comparison theory.
No external literature result is used as a proof input.

## Implementation and build evidence

All mathematical sources are stand-alone candidate modules, not imported by the
production package. See build.log, kernel.log, axioms.log, source-sha256.txt and
the non-production Audit*.lean.txt probes. The native stock cache was built
at `32e52189157693b0d19a2a486c9e9f16267c5b69`; none of its existing Lean
dependencies changed on the canonical status base (tracked Lean changes to old
paths are limited to the monolithic exporter, which is not imported). The stock
CL-219 dependency build completed 1157 jobs. Candidate compilation into an empty
directory uses that native dependency cache; all 23 candidate modules were then
checked with independent leanchecker. No mathlib or host-arithmetic proof escape.

## Result and remaining obligations

The outstanding native bridge is supplied: general strict-width preparations are
reduced to the actual mixed-width orbit, the first-row criterion is classified,
and the concrete signed three/six reads distinguish row return from state return.
The earlier CL-241 sealed candidate remains the support for the already completed
selected-depth transfer. Independent scientific review and potential production
integration have not occurred.

## Integration and paper placement

Paper H, local/global transport and intrinsic-clock tests. In a reviewed migration,
retarget the candidate imports to a new native Phase3 package and register its
exact declaration anchors. This is a fixed preparation and prescribed sequence;
it is not autonomous physical time, finite-speed propagation or exclusive
single-event selection.
