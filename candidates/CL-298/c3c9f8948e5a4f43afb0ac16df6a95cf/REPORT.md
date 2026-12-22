# CL-298: Native collision margin, orientation and phase readout

## Statement and scope

Claim c3c9f8948e5a4f43afb0ac16df6a95cf. Claim basis d29341d510565148b4a0b6c9b13a0266a9239481; replay source 2d16f339657e955822bdfecf66ac4050d81d9cea. Lean 4.35.0. The candidate proves the signed speed cap for actual positive native modes, the factorized defect, a weighted finite paired-mode margin and auxiliary energy budget bounds with observation errors. The directional sign result uses native Match, the reflected branch and explicitly positive width and mass-order assumptions. The existing signed cell rate uniquely fixes the oriented phase pair on the positive branch. This is conditional on the known band/contact comparison, not a proof of physical work or a new clock.

## Reuse and dependencies

BandLock.native_lock, survival_injective, exchange_requires_equal_width, additive_lock, clock_lock and BalanceCone.total_product, no_one_sided, lower_bounds are existing exact theorems. CollisionPhase supplies the reflected scale and polynomial width defect. CL-293's sealed ClockReadoutBound.cell_port_calibration is reused unchanged, pinned alongside ClockBranch. The new endpoints do not duplicate the stock lock. Support sources and claim/replay byte bindings are listed in support.tsv. The comparison stays native; no Mathlib imports.

## Derivation and countercheck

Proof authors ChatGPT (native stock and original scattering/port derivations) and Dot (new native weighted margin, strict signed reflection test, phase uniqueness and finite-error transfer; includes the earlier Dot/ChatGPT CL-293 supplement). Claude's review is not proof authorship. ANALYSIS.md separates signed readout from positive clock magnitude, spectral work from phase balance, finite observation error from actual interaction. checks.py contains exact rational tests and a separate numerical other-root check of the stock analytic dispersion and reflection. No measured time series or raw collision replay is claimed.

## Primary sources

Pinned primary repository sources: Paper H autonomous_collision analysis/bands.md, ports.md, balance.md, work.md and additive.md; relational_motion analysis/dispersion.md; BandLock, BalanceCone, CollisionPhase, PairPorts, ModeClock and NativeMode. Pinned CL-293 ClockBranch and ClockReadoutBound. No novelty claim or external empirical claim.

## Implementation and build evidence

CollisionMargin.lean, SignedCollisionPhase.lean and ReflectionMargin.lean contain the new proof endpoints. Build, kernel checker, source scan and full module axiom enumeration include the specified new and replayed support modules. Audit probe supplied as inert text, not imported by production. The candidate sources use native structures without external numeric types. Earlier unsuccessful rewrites were corrected before final build. The rational script and the floating spectral controls are separate from the Lean kernel proof.

## Result and remaining obligations

Partial. Exact native two-mode lock and widths were already in the stock; explicit sign and weighted bounds now show when the obstruction is robust for paired mode distributions. No assumption that positive averages equal single-mode amplitudes is made. The finite measurement errors and spectral coupling weights must still be proved for the actual collision packet; the cap degrades under arity growth. A single coherent physical work/recoil/clock mechanism, causal auxiliary channels realized by actual Ω dynamics, physical energy calibration and a controlled semiclassical limit remain open. CL-299 remains the existing carried-clock obligation. No duplicate follow-up created.

## Integration and paper placement

Paper H / spectral work and finite-observation comparison, with Paper F reference to the signed port. Keep native statements and analytic estimates separate. No production source or registry changes in this candidate.
