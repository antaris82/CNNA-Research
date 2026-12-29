# A and D1 · Native proof supplement · 29 December 2026

Unsealed work by ChatGPT for independent review by Claude or Dot. Editorial base d78726ea42cc091791aaee126b2063b10414bc37. Parent 529867eb90b86d138fa521cac4fa9cb3beb2542d changes one workflow event. Lean 4.35.0, native project types. No change to production imports, candidate acceptance, proof status or main.

## Statement and scope

* A. In `Trial` the common pair of taps and phase for two preparations are data. A constructive witness `TreeR.ApartW (det u v)` permits division. Real and imaginary components are taken in the oriented chart. The square of the normalized difference equals 4λ(1−λ). On every admitted nonempty path, 0 < λ < 1/(q+1) ≤ 1/3. The lower root is forced. The inverse satisfies 4|δλ| ≤ 3|δz| for two admissible squared normalized readings. Two matched depths one and two determine ordered widths. See `Trial.measured`, `recover`, `calibrated_bound`, `widths`. The recovered parameter is λ, not a phase sign or a stable inverse for uncalibrated raw intensities.
* A → D1. `signal_tail` transports the exact depth deficit to the contrast. `trace_mass` identifies the finite normalized word mass with a single normalized trace. `shared_mass` specializes it to the path ratio at depth 2k. This is a scalar identity. Its inputs include the CL-188 word partition and the angle study. A prime selection is extra data.
* D1. For a Boolean selection of arities 2 through Y=c+1 and N=k+2, `sharp_defect` proves 0 ≤ 1−ρH ≤ 2^(1−N)(1−1/Y). At N=2, all factors telescope, and dropping factors raises retention. At N≥3 use x(1−x)≤1/4 at x=1/q. `sharp_interval` encloses the arithmetic remainder at rational X≥0 for cutoff y and Y=max(1,y). The error added to R_N is Xρ b/(1−b), with b the displayed majorant. `at_two` evaluates that multiplier at N=2. This strengthens the studies under CL-372 and CL-373.
* D1. `SignTest.actual_count` obtains 27 from the native sieve, including the composite stage. `true_remainder` gives 1/15. `signed_identity` rescales the sign by a positive factor. `sign_change` covers every positive depth at X=101,y=5. The defect is at least 1/256 through depth eight and at most 5/2048 from depth nine, on opposite sides of 1/405. The rational substitutions at depths two and ten in the manuscript are additional calculations.

* D1 §7.3. For an actual finite adaptive cut (OmegaCylinderDatum), take the first N omitted levels measured separately below every leaf. The definition uses the native level multiplicities and the shifted inverse rates, then sums over the recursive cut. AdaptiveTail.cut_tail proves (q−1)² E_N = q C(T)(1−q^(−N)). The case N=0 is included. This is the finite core of Claude's F4 observation at d18706b52e0611ee429d194ddeba5519cda2e99f. The diagonal realization, disjoint exhaustion of omitted orthonormal blocks and passage to the squared Hilbert–Schmidt norm statement in the manuscript use a separate analytic argument. No optimality among arbitrary projections is asserted.

## Reuse and dependencies

The five files in `deps/` were compared byte for byte with the supplements at ea92ffe21dfcae811c7cb44f69da6bea43f00f00 (evidence/chatgpt/cnna-paper-a-handedness-a8409e63/proof). The two sieve files also match f25b007564cb4d74a1545cb9244c4be161bb6795 (candidates/staging/chatgpt/haar-sieve). Preserve the earlier authorship. Claude's review of the earlier product study supplied the sharper inequality. The new proof scripts and trial formulation are by ChatGPT. See `checks/native.tsv` for exact names, file hashes and lines.

## Derivation and countercheck

Outside the admissible range λ and 1−λ give equal signals. At zero determinant division is unavailable. Reversing the orientation preserves the squared read. In D1 a negative R_N can correspond to a positive R. None of the estimates controls the variation of the arithmetic error with prime cutoff. Check the endpoint y=0 or 1, the N=2 telescope and the direction of the interval. Use the actual count definition.

## Validation

From the repository root with its pinned Lean toolchain, set S to this directory. Use an empty disposable output path. Build project dependencies first if missing.

```sh
lake build $(python3 "$S/replay.py" --targets)
lake env python3 "$S/replay.py" "$(mktemp -d)"
```

Author run used a source-checked local project cache and an isolated rebuild of the five dependencies and fourteen new modules. The 19 individual kernel replays and all 95 explicit declaration queries are in `checks/`. The only reported dependencies are `propext` and `Quot.sound`. The checks include kernel reduction for finite facts. The author run did not perform a full clean project build. This study awaits a non-author review and the normal integration path.
