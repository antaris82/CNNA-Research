## Statement and scope

CL-209, claim 4be30e5609ff471fbb6d8a4a21a15d9b. Source c0227ebaa97519d68213d36319213dfb9c00e0ba and event-only replay b871e9b01b5b82e200ca5987269b858a2bc5778c (tree 73af1f02d144ee799ebca980f8c55956db4ca3fb), Lean 4.35.0. Let d be a nonnegative rational block duration, b any native R249 reference index, and k a native round count per block. In Lean, the sampler count at n*d stays within a single finite round-count budget of n*k for all n if and only if d equals exactly k times the actual reference chord. This is equivalent to the purely rational equality d²=k² chordSq(b). When it holds, the counts match exactly at every zero-origin block boundary.

A second native endpoint also permits a nonnegative start time t and arbitrary initial count a. If the sampler count at every t+n*d equals a+n*k with d positive, the actual chord must be rational. A periodic emitted-count word after any warm-up would have that affine form at full cycle boundaries; this interpretation assumes equally spaced rational input durations and exact reproduction of the sampler. The formal theorem does not impose periodicity on an arbitrary dynamical system.

## Reuse and dependencies

The exact sealed support sources and hashes are in support.tsv. RationalChordSampler supplies sample_exact_grid, sample_until_not_next, and chord_square. ChordCountComposition supplies before_next_read, read_mono, read_add and sum_bounds. TreeR.archimedean and exists_rat_between already provide the constructive Archimedean and density facts. No native endpoint for a uniformly bounded cadence error at this sampler was found in the prior CL-209 packages or Paper H source. In contrast to the finite-list theorem in c0227eb, this result restricts to one repeated cadence and allows bounded cumulative error.

## Derivation and countercheck

The rational sample certificates place n*d between the two adjacent chord reads. A uniform budget e on both sides forces n*d ≤ n*k*chord+(e+1)*chord and n*k*chord ≤ n*d+e*chord for all native counts n. If either slope were strictly greater than the other, rational density gives a positive rational lower bound on the gap and the constructive Archimedean bound produces a multiple larger than the fixed error. Therefore slopes agree, and the exact squared-grid certificate then gives equality of counts. The shifted corollary uses the existing one-tick sum bound to absorb the start offset and then invokes the same rigidity. Since positive d forces k positive, the exact alignment expresses the chord as the rational d/k.

The independent rational control computes the floor by integer square comparisons, tests drift past several budgets and checks positive alignment. In actual arity 5 the independent exact control recovers squared chord (88/125)² and counts 125 new ticks per 88 units at shifted block boundaries. The unique rational arity classification and minimum 88 states for unit cadence remain separate analytical work, not Lean endpoints here.

## Primary sources

Project primary source: Paper H CLOCKS.md §1 at c0227eb, defining the actual norm chord and exact finite sample, and §4 distinguishing its finite rounding from a continuous action: https://github.com/antaris82/CNNA-Research/blob/c0227ebaa97519d68213d36319213dfb9c00e0ba/knowledge/reports/PAPER_H/CLOCKS.md. Related historical source: Morse and Hedlund (1940), Symbolic Dynamics II. Sturmian Trajectories, DOI 10.2307/2371431; publisher landing verified but full text not available here. The candidate does not invoke its symbolic trajectory theorems or assert novelty of the general floor-slope estimate.

## Implementation and build evidence

ChordCadenceDrift.lean is an isolated native module. The main endpoints are bounded_iff_alignment, bounded_iff_squared, exact_at_alignment, and shifted_cadence_makes_chord_rational. replay.txt recompiles against hashed support files and pinned dependencies, runs leanchecker, enumerates every constant with a temporary external axiom audit, and runs an independent rational control. See build.log, axioms.log and control.log. No production files or gates changed.

## Result and remaining obligations

Partial CL-209: native rigidity of bounded cumulative error and exact shifted-cadence rationality condition. The chosen rational cadence and supplied chord reference are not derived clocks. Neither the global phase convergence nor boost covariance follows. These remain existing CL-209 work, not new duplicate obligations.

## Integration and paper placement

Paper H, CLOCKS.md §1, alongside the exact carry and memory controls. Keep the rational rate test separate from the norm-angle continuum comparison and from the physical time hypothesis. Supply unchanged support modules with any integration under the usual independent review.
