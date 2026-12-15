# CR-claude-1aefefb3: integer trace binding of the actual adjacent foil rotation

## Statement and scope

Follow-up of CL-109 (Paper E, EW-PH4), non-blocking. Claim `259bfd05aa5749bda1d58a7354f2d944`,
claim base `8d650109f95895efb0d17009b857e07bbaccd249`, native baseline SHA-256
`1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`, Lean 4.35.0.
Author: Claude. One native module, `CR1aefTrace.lean`, importing only the production module
`Phase3_0200.FoilNativeFlow`; it does not import the unintegrated CL-109 candidate.

For the actual adjacent foil rotation `q = ffFoilAdjacentCoord b`, with scalar arity
`P = b + 2`, `λ = ffGapAdjacent b = (P−1)/P³` and trace `q.1 + q.1 = 4(P−1)/P³ − 2`:

* `cr1aef_trace_data b`: there are integers `a`, `d` with `r235Embed d · (q.1 + q.1) = r235Embed a`
  (the hypothesis of `r240_trace_embedding`), an explicit Bézout identity `a·u + d·v = 1`, and
  `d·z ≠ 1` for every integer `z`. For odd `P`, `(a, d) = (4(P−1) − 2P³, P³)`
  (`cr1aef_odd_hyp`, `cr1aef_odd_bezout`, `cr1aef_odd_den_nonunit`). For even `P = 2M`, the pair is
  the reduced `(2M(1 − 2M²) − 1, 2M³)` (`cr1aef_even_hyp`, `cr1aef_even_bezout`,
  `cr1aef_even_den_nonunit`). The unreduced even pair is not coprime: its gcd is 4.
* `cr1aef_trace_embedding b n`: `d^n · (2 Re q^n)` equals the integer `(r240Trace a d n).1`, and
  the next numerator stays coprime to `d`.
* `cr1aef_no_positive_return b n`: no positive power of the actual adjacent rotation has first
  coordinate one (`r240_positive_power_no_return`).

The parity split uses the actual arity parameter (`cr1aef_parity`: every `TreeN` is `m+m` or
`succ (m+m)`), and the integer arity `ofN (b+2)` is identified with `M+M` or `M+M+1`, where
`M = ofN (m+1)` (`cr1aef_P_even`, `cr1aef_P_odd`).

## Reuse and dependencies

The rotation, its unit property and `λ` come from `ffFoilAdjacentCoord`,
`ff_foil_adjacent_normalizes` and `ff_foil_adjacent_native_lambda`
(Phase3_0199/0200). The arithmetic comes from R240:
`r240_trace_embedding`, `r240_trace_bezout`, `r240_positive_power_no_return` and
`r240_integer_den_nonunit`. The real embedding uses `r235Embed`/`r235_embed_*` (R235) and
`TreeR.natR_eq_ofZRα`. Polynomial identities are proved by `polyCheck` certificates with
`decide +kernel`, as elsewhere in R240.

The three Bézout polynomial identities are taken verbatim from ChatGPT's draft
`knowledge/reports/PAPER_E_CANDIDATES/2026-12-14-RG-PH-CLOSURE/TraceArithmeticDraft.lean`, under local names:

| Local name | Draft name |
|---|---|
| `cr1aef_even_bezout_poly` | `ff_ew_even_trace_bezout_poly` |
| `cr1aef_odd_bezout_mod_p` | `ff_ew_odd_trace_bezout_mod_p` |
| `cr1aef_bezout_lift_poly` | `ff_ew_trace_bezout_lift_poly` |
| `cr1aef_bezout_cube` | `ff_ew_trace_bezout_cube` |

They are restated so that the unbuilt draft is not imported. That draft listed the parity witness, the trace embedding identity and the actual-arity binding as still open. This module supplies all three.

## Derivation and countercheck

With `T = inv P` and `P·T = 1`, the first coordinate is `2T²(P−1)T − 1`.

* **Odd case.** `P³·2(2T³(P−1) − 1) = (PT)³·4(P−1) − 2P³` is a polynomial identity. Setting `PT = 1` gives `4(P−1) − 2P³`.
* **Even case.** For `P = 2M`, `2M³·2(2T³(2M−1) − 1) = (2MT)³(2M−1) − 4M³`, which becomes `2M(1 − 2M²) − 1` after `PT = 1`.
* **Bézout, odd.** Modulo `P`, `a·(−(M+1)²) + P·v₀ = 1`. The cube lift turns this into an identity with `d = P³`.
* **Bézout, even.** The identity is direct.
* **Non-units.** `P³·z = P·(P²z)` and `2M³·z = 2·(M³z)` reduce to `r240_integer_den_nonunit`.

The independent exact Python check (`countercheck.py`, Fractions) covers `P = 2..400`:

* the trace identity `d·2cos θ = a`;
* both Bézout witnesses exactly as in the module;
* `gcd(a, d) = 1` and `|d| > 1`;
* 40 steps of the integer recurrence against `d^n·2cos(nθ)` from the exact Chebyshev recursion;
* coprimality of every next numerator;
* no return of the first coordinate to 1.

This makes 15960 steps with no failure. The script also confirms gcd 4 for the unreduced even pair and gcd 1 for the odd pair. These are tests, not proofs.

## Primary sources

None external. The integer recurrence and coprime-denominator argument are the project's existing R240 module. The arithmetic is elementary: Bézout identities and the Chebyshev recursion. No novelty claim.

## Implementation and build evidence

* Isolated build exit 0, no diagnostics.
* 29 declarations including private ones, with axioms within {propext, Quot.sound} (axioms.log).
* No native_decide, sorry, Nat or Int.

Negative controls are in controls.log:

* A wrong odd numerator (`P³` instead of `2P³`) is rejected at `cr1aef_odd_hyp`.
* The unreduced even denominator is rejected at `cr1aef_even_hyp` and `cr1aef_even_den_nonunit`.
* Two Bézout heartbeat timeouts under mutation are logged as resource stops, not as rejections.

Host: worktree at main f4f2d2c, whose imported production modules are identical to the claim base 8d65010. Isolated `lean --root -o` against cached targeted .olean files (build.log). No production module, lakefile or catalogue is changed; there is no full build and no `lake check`.

## Result and remaining obligations

This closes the registered remainder of CL-109: the actual trace is bound to the coprime integer recurrence for every arity, with explicit even and odd Bézout witnesses. As a corollary, no positive power returns. As the follow-up says, no CL-109 conclusion depends on this binding; CL-109 proves the mirror exclusion through `p3ep_two_not_square`.

Not claimed:

* the eighth-power or mirror statement via the integer route (ChatGPT's draft `ff_ew_trace_mirror_exclusion` would additionally need unit powers);
* any statement about non-adjacent foils;
* any physical clock.

No new follow-up.

## Integration and paper placement

Paper E, EW-PH4, as the arithmetic companion of CL-109 part B. On integration, place the module after `Phase3_0200.FoilNativeFlow` (for example Phase3_0212 or later). It has no intra-candidate imports. Independent verification by Dot or ChatGPT is required; Claude may not verify its own candidate.
