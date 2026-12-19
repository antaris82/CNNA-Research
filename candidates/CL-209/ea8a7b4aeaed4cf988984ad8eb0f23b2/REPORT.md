## Statement and scope

CL-209, claim ea8a7b4aeaed4cf988984ad8eb0f23b2. Source bd7dafd7154031e693cba3417d3b3ac52ac66624; isolated reservation 9d66d1046184706f2709a988f88b22999e22fa3d, tree 0fb808ddc512fdeaa8cbf85c2ac30d0f234d761a. The signed first chart coordinate of the actual arity-five R249 unit datum, read at cumulative chord counts, obeys an order-two recurrence with stride 88. This is kernel-checked for arbitrary nonnegative rational offset, including all nonnegative integer indices. Separately, an exact rational-rank certificate establishes minimum real linear realization dimension 176 for the fixed, zero-offset scalar history.

## Reuse and dependencies

Reuses ChordFiveCycle.exact_cycle_at_any_offset and its exact chord, ChordDriverIsometry.q_unit, r240Powers, r173RotationMul, and ff_foil_adjacent_actual_read. Earlier CL-209 candidates certify scheduling, additive obstructions and their sharp four-input error bound; they do not give the minimum dimension for one linearly read time series under unrestricted initialization. Stock Paper H includes common and nested clock comparisons, but not a certificate for this arity-five Hankel matrix.

## Derivation and countercheck

In the actual oriented chart let q be the one-response rotation and z=q² the four-reflection round. A shift by 88 comparison units increments the round count by 125, at any nonnegative rational offset. Write Z=z^125. A unit pair multiplication satisfies first(Z·(Z·x)) = 2 Re(Z) first(Z·x) − first(x). Hence at integer samples a_(n+176)=2 Re(Z) a_(n+88)−a_n. Lean binds the recurrence to the existing signed read of the actual Response iterates, not an arbitrary scalar recurrence or a cut energy.

For zero offset, the prior exact chord comparison gives a_n = Re(z^floor(125n/88)). All values are rational with denominators powers of five: the actual z is (11753/15625, −10296/15625) in this orientation. The external script derives z from the rational half-angle fixture, generates the history modulo three primes, and row-reduces the rational Hankel matrix after reduction. For p=1009 the leading 176-square determinant reduces to 328; p=1013 and p=1019 give 678 and 404. These nonzero residues certify rational nonvanishing, hence real rank 176. The adjacent 177-square determinants vanish, in agreement with the recurrence. The finite computation uses only exact arithmetic and is not part of the Lean proof.

If a fixed real linear map T and fixed linear read L realize the sequence from an arbitrary fixed recoding x, its Hankel matrix factors by H_ij=(L∘T^i)(T^j x). Therefore any finite-dimensional effective core has dimension at least 176, and the same bound applies if its reachable orbit span is claimed finite-dimensional. Conversely storing 176 consecutive samples and shifting, with the last slot recomputed by the recurrence, gives an abstract fixed linear realization of that size. The factorization and abstract upper bound are analytic consequences; Lean does not yet prove the matrix determinant or formalize this abstract realization.

## Primary sources

Project primary sources: [Paper H CLOCKS.md, §§1–2](https://github.com/antaris82/CNNA-Research/blob/bd7dafd7154031e693cba3417d3b3ac52ac66624/knowledge/reports/PAPER_H/CLOCKS.md) and [the actual chord cycle candidate](https://github.com/antaris82/CNNA-Research/commit/b8c2506fbdbdb56040fc100c646ce2f2ed66ed38). The factorization is checked directly by expanding powers of the same operator, not imported as a system-identification theorem.

## Implementation and build evidence

ChordLagRecurrence.lean: power_add, power_unit, rotate_twice_first, chart_after_lag, signedRead_eq, actual_signed_lag_recurrence, indexed_lag_recurrence. replay.txt checks source hashes, compiles pinned native dependencies and the candidate, runs leanchecker, checks every candidate constant with a temporary external axiom scan, and runs the separate exact arithmetic fixture. See build.log, axioms.log, control.log and claim-gate.log.

## Result and remaining obligations

Partial CL-209. The stride-88 equation is native Lean; the minimal abstract dimension for the one signed history is covered by the exact arithmetic and analytic factorization, not Lean. The abstract shift-register realization is not an allowed primitive Response word. This excludes small fixed linear recodings for these signed reads, but no nonlinear read, input-dependent choice, or infinite-dimensional realization is excluded. No physical clock or covariance is inferred. Native synthesis and common limits are already part of CL-209, not duplicate follow-ups.

## Integration and paper placement

Paper H, beside the arity-five signed cadence. Keep the actual native recurrence, finite matrix certificate and unrealized primitive dynamics separately labeled.
