## Statement and scope

CL-109 (Paper E, E-W1–W9, EW-PH4), native, Lean 4.35.0, claim fb38b75102774816984d44a31b4065e0,
base c3fd1c85ebafdc2235a62b21e8bca60f71e7c996, author Claude, verifier ChatGPT. Built against host
commit d9a076355d99e16f3a948ce63105e5506f306f78 (the later main commits up to 14f8b58 add only
unrelated candidate files outside the import closure).

Setting: binary lateral site (`g.arity = 0`), actual protected feeder `ffFoilProtectedFeeder`
followed by actual protected rounds `ffDRPProtectedRounds` at horizon `s n` (`c109State`), actual
adjacent foil chart `C(x,y)` and actual adjacent foil rotation `q = ffFoilAdjacentCoord b` with
arity `P = b + 2 ≥ 2`, `λ = ffGapAdjacent b = (P−1)/P³`, `q.1 = 2λ − 1` (trace `4(P−1)/P³ − 2`).

**Part A (C109Feeder.lean): feeder on a general chart.**
- `c109_feeder_pair_left/right`: packet reads `x + y`, `x − y`; `c109_feeder_total`: energy `x² + y²`.
- `c109_feeder_stored`: the stored vector is exactly `ffDRPStored p g ((x+y)/2) ((x−y)/2) j`,
  `j = s (s (ffDRPProtectedAge n))`, for every horizon `n` (persistence), via a zero-energy
  difference (no feeder linearity used).
- `c109_feeder_register_energies`: `(x+y)²/2` and `(x−y)²/2`; `c109_feeder_register_complete`: they sum
  to `x² + y²`. `c109_feeder_zero_state`, `c109_feeder_mirror_left/right`: zero input and the two
  initial mirror inputs (`y = ±x`) are handled exactly (the other register is dark).

**Part B (C109Trace.lean): no finite exact mirror hit from the axis, all `P ≥ 2`.**
- `c109_power_first_rational`: every actual power has a rational first coordinate (rational
  Chebyshev recurrence `r_{n+2} = 2 q.1 r_{n+1} − r_n`, `c109_power_first_rec`).
- `c109_mirror_defect_rational`: `x_n² − y_n² = 2r_n² − 1` with `r_n` rational and `2r_n² − 1 ≠ 0`,
  because `(2r_n)² = 2` contradicts the existing native `p3ep_two_not_square`
  (`Phase3_0137.TwoNonSquare`). Hence `c109_no_finite_mirror` (`x_n² ≠ y_n²` for every `n`,
  including `n = 0`) and `c109_mirror_defect_apart` (apart from zero).
- `c109_axis_fed_records_both_lit`: from the actual axis chart `C(1,0)` after `n` actual ticks,
  fed and protected, the product of the two register energies is `> 0`; both registers are apart
  from zero. No finite exact exclusive record.

**Part C (C109Clock.lean, C109Main.lean): rational doubled clock, no trigonometry.**
- Doubled tick `Q = q·q` (`c109_dbl_powers`: `2n` actual ticks = `n` doubled ticks);
  `c109_Q_data`: `Q.1 = C = 2a² − 1` rational, `Q.2 ≤ 0`, `Q.2² = D = 1 − C²` rational.
- `c109_rational_bounds` (all `P ≥ 2`): `C ≥ 0`, `a ≤ 0`, `1 < P²D` (via `16P²D ≥ 36`),
  `D ≤ 16/P²`, `D = 16λ(1−λ)(1−2λ)²`.
- `c109_step`: one doubled tick from an uncrossed unit state (`y ≤ 0`, `d = x + y ≥ 0`) gives
  `y' ≤ 0`, `x' − y' ≥ 0`, `d' ≤ d + Q.2` (because `x − y ≥ 1`), `−d' ≤ (−Q.2)(x − y)`, `(x−y)² ≤ 2`.
- `c109_first_failure`, `c109_generic_clock`: with the decidable rational uncrossed test and
  `P·(−Q.2) > 1` (`c109_sweep`), there is a first failure `k + 1 ≤ P`; at the crossing state
  `d ≤ 0` and `d² ≤ 2Q.2²`.
- `c109_nearest_generic`: across the crossing step the two mirror distances cannot both exceed
  the half-step threshold: `¬(1 − c < d_k² ∧ 1 − c < d_{k+1}²)`.
- **`c109_doubled_clock`** (main, all `P ≥ 2`): there is `k` with `k + 1 ≤ P`, the rational test
  `2r² > 1` holding at doubled indices `0..k` and failing at `k + 1`; the actual chart axis after
  `2(k+1)` actual ticks, fed and protected, stores a left (wrong) register energy `≤ D ≤ 16/P²`
  and a right register energy `≥ 1 − D`; and the nearest of the two adjacent clock states
  (`2k`, `2k+2` ticks) has wrong-register energy `≤ 4λ(1−λ)` in the form
  `¬(4λ(1−λ) < EL(2k) ∧ 4λ(1−λ) < EL(2k+2))`.

**Part D:** `c109_feeder_quarter_average`: over the four quarter-phase inputs the left register
energies sum to `2(x² + y²)` (average exactly half; the right register follows by completeness).
Not exclusive.

Scope and non-claims: the feeder and the clock are prescribed (the stopping index is read off the
rational trace), not produced by the foil dynamics; no autonomous trigger, no measurement or
collapse interpretation. Distinct from CL-108 (two-sibling Gram collective/contrast, no feeder) and
from the open actual-trigger problem. No `P → ∞` limit theorem beyond the explicit bounds
`D ≤ 16/P²`, `4λ(1−λ) ≤ 4/P²`.

## Deviations from the registered text (for the verifier)

1. **No-mirror route.** The registered text asks to bind the trace to a coprime integer recurrence
   (eighth-power return contradiction); the claim note planned parity Bézout witnesses. The proof
   here uses the rational trace and the existing native irrationality of `√2`. The conclusion
   (no finite exact mirror hit for every `n` and every `P ≥ 2`, initial mirrors and zero state
   separately) is fully proved; the integer/coprime binding of the trace itself is **not**
   formalized. It is not needed for any conclusion here; it is opened as a follow-up change so it
   is not dropped silently (see Result).
2. **Nearest-mirror bound.** The registered text states wrong-register weight
   `≤ 4(arcsin √λ)²`. `arcsin` is not native; proved instead the rational bound `4λ(1−λ)`, which is
   sharper: `4λ(1−λ) = sin²(2 arcsin √λ) ≤ 4 arcsin² √λ` (analytic remark, not in Lean; numerically
   confirmed in countercheck.log). For the first-crossing state alone the arcsin bound is false
   (P = 10: wrong energy 0.121 > 0.0361; P = 300: 1.76e-4 > 4.43e-5); there the proved bound is
   `D ≤ 16/P²` (ratio EL/D up to 0.994, so `D` is essentially sharp).

## Reuse and dependencies

Imports: `Phase3_0201.FoilProtectedFeeder`, `Phase3_0201.FoilProtectedOverlap` (Part A),
`Phase3_0200.FoilNativeFlow`, `Phase3_0137.TwoNonSquare` (Part B); C and D build on A, B.
Reused: `ffFoilProtectedFeeder`, `ff_foil_feeder_*`, `ffDRPStored`, `ff_drp_protected_fixed_energy`,
the `omegaHaarCompletion_pair_*` algebra, `ff_foil_adjacent_actual_iterate`,
`ff_foil_adjacent_native_lambda`, `ff_foil_adjacent_normalizes`, `r240_mode_coord_unit`,
`r240Powers`, `r173Rotation_*` (mul_unit, mul_assoc, mul_one), `p3ep_two_not_square`,
`p3cy_adjacent_angle_strict`, `r84C_sqrtR_nonneg`, `r84C_mul_nonneg`, `omegaRealTwo_nonneg`,
`TreeR` order/apartness lemmas. New: a small TreeR order toolkit (`c109_le_one_of_sq`,
`c109_one_le_of_sq`, `c109_sq_le_sq`, `c109_pos_of_mul_pos`, `c109_mul_self_nonneg`, …); a check
for existing equivalents found only QStar versions (`Foundation/Shared/Foundation/Algebra`,
`OrderedField`), not TreeR ones.

## Derivation and countercheck

Clock: `d = x + y`, `e = x − y`, doubled tick `(c, σ)` with `σ ≤ 0`:
`d' = c d + σ e`, `e' = c e − σ d`, hence `e e' + d d' = c(e² + d²) = 2c`. Uncrossed
(`d ≥ 0`, `y ≤ 0`) gives `e ≥ 1`, so `d' ≤ d + σ` and `d_k ≤ 1 + kσ`; `P(−σ) > 1` forces a crossing
by `k + 1 ≤ P`. At the crossing `0 ≤ −d' ≤ (−σ)e`, `e² ≤ 2`, so `d'²/2 ≤ σ² = D`. Nearest: if both
`d_k², d_{k+1}² > m = 1 − c` then `(e − e')² + (d² − m) + (d'² − m) + 2(d(−d') − m) = 0` with every
summand nonnegative and three positive (the last via `(d(−d'))² > m²`), contradiction.

Independent countercheck (`countercheck.py`, exact rationals for λ, C, D, trace; floats only for
the sqrt-dependent energies; separate script logic, not a transcription of the Lean proof):
P = 2..300, trace up to n = 400: no mirror hit; clock index `k+1 ≤ P`; `C ≥ 0`; `16P²D ≥ 36`;
`D ≤ 16/P²`; EL ≤ D, ER ≥ 1 − D at the crossing; nearest state ≤ 4λ(1−λ) ≤ 4 arcsin²√λ; feeder
and quarter identities on rational spot values. 0 failures (countercheck.log).

## Primary sources

Irrationality of √2 (classical; native here via `p3ep_two_not_square`); Chebyshev recurrence for
powers of a planar rotation (classical). No novelty claim for these; the content is their binding
to the actual protected feeder and foil rotation.

## Implementation and build evidence

Four modules `C109Feeder`, `C109Trace`, `C109Clock`, `C109Main` (namespace
`LocalStar.Rootless`). Isolated build exit 0, 0 warnings, 0 errors each; full axiom dump of all 63
theorems: 48× [propext, Quot.sound], 12× [Quot.sound], 3× none (axioms.log). No Nat/Int/Rat/Fin,
Mathlib, Classical.choice, native_decide, sorry. Two mutation controls rejected; one further
mutation attempt ended in a heartbeat timeout and is logged separately as a resource stop, not as
a control (controls.log).

## Result and remaining obligations

CL-109 parts A, B (conclusion), C (termination, crossing bound `D ≤ 16/P²`, nearest bound
`4λ(1−λ)`), D closed. Follow-up change opened for the remainder: binding of the actual trace to
the coprime integer recurrence (R240 `r240_trace_embedding` / `r240_trace_bezout` with explicit
parity witnesses), optional route, no conclusion here depends on it.

## Integration and paper placement

Proposed: four new modules in the Phase III research tree (e.g. `Phase3_0213.*`) via an additive
configuration migration; Paper E, EW-PH4. Anchors: `c109_feeder_stored`,
`c109_feeder_register_energies`, `c109_no_finite_mirror`, `c109_axis_fed_records_both_lit`,
`c109_doubled_clock`, `c109_rational_bounds`, `c109_feeder_quarter_average`.
