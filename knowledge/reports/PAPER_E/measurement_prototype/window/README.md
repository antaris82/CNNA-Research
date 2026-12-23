# A local phase release driven by the CL-288 collision stream

## Exact finite specimen

`CNNA.PaperEWindow.Binary.witness` is the primary result. For every allowed root
and sites, prepare the CL-288 arity-two stream and two copies of the existing
charged Ω phase-release detector. One fixed update then gives

| Update | Left bank | Right bank | New right record |
|---|---|---|---|
| 0, 1, 2 | Ready | Ready | none |
| 3 | Ready | Record at age one | one |
| 3 + n, n positive | Ready | Record at age 1 + n | none |

`Binary.lamp_witness` evaluates the squared norm in the actual record output
cut. The right reading remains one. A persistent reading and a fresh deposit
are different observables. The state theorem fixes the entire bank vector.
`record_cross` proves orthogonality at distinct ages.

## Inputs and local coupling

1. The stream follows `JointStep.step` from `prepare r173RotationOne` with quiet
   inlet, arity parameter b and multiplier `siblingPhase b`. Its collision
   uses the existing foil rotor. The beat, initial orientation and choice of
   analyzer belong to this preparation. The two bank factors are distinct
   copies of the Ω energy completion. The labels g and i can coincide.
2. Each copy begins at `ffDRPPhaseReady`. Ready and Armed are orthogonal,
   each of squared norm two. The initial reserve supplies the outgoing record.
3. For each emitted pair (x,y) the analyzer increments the local scores by
   (x+y)²/2 and (x−y)²/2. A tick uses the scores available at its beginning,
   then incorporates the pulse produced during that tick. Scores account
   for energy stored by the stream. Counting them again as independent
   energy stores would double count. No remote score enters either gate.
4. The chosen law uses local onset a, gain k and accumulated score L.
   Put χ = clamp(k(L−a),0,1). With R = Ready, A = Armed and the Ω pairing B,
   the gate and following step are

   $$
   v=\sqrt{\chi}\,R-\sqrt{2-\chi}\,A,\qquad
   Gx=x-\tfrac12 B(v,x)v,\qquad
   x'=\mathrm{PhaseReleaseRound}(Gx).
   $$

   The definition uses a rational clamp lifted to completed reals and native
   square roots. It does not branch on equality of reals. The specific clamp,
   inverse width, onset, choice of phase modes and one-tick latency are
   additional modelling choices. Energy conservation does not select them.

## Reasoning and theorem map

* `WindowGate` proves B(v,v) = 4 and preservation of the entire pairing
  for a common fixed control. At χ = 0 the gate fixes Ready, at χ = 1
  it maps Ready to Armed, and at every χ it fixes every record mode.
  Algebraically the action on Ready is
  (1−χ)R + √(χ(2−χ)) A. The formal development uses the reflection directly.
* `WindowRelease` composes the gate with the existing release and shift.
  Armed becomes an age-one record. Ready stays charged. Every old
  positive-age record advances regardless of future controls. The lamp
  is the projected Ω norm weight in child 2 of the release bank.
* `WindowBooks` identifies CL-288's actual two scores. For any b, n, m
  their mixed-time sum is strictly below one. When the two onsets sum to
  at least one, at least one detector is strictly below onset at those
  times. This constructive disjunction follows from cotransitivity of
  strict order. Nonnegative gain ensures zero response below onset.
  `exclusive` treats one scheduled contact per arm separately.
* `WindowSpan` proves the invariant span for repeated contacts. A saturated
  contact removes every residual Ready component. The resulting finite
  linear combination of positive-age records advances without further
  deposits. On this span B(x,y) is twice the lamp-projected pairing.
  A stored state of squared norm two therefore reads one. A partial
  transfer may populate more than one age before saturation.
* `CNNA.PaperEWindow.tick` in `WindowMachine` updates the
  collision state, two scores and two Ω bank states. The iteration uses
  no clock argument, supplied event sequence or stopping rule.
  `stream_book` proves equality to the CL-288 histories.
  `tick_balance` accounts for a possible incoming head. With the chosen
  quiet inlet `drive_balance` proves the constant ledger 1 + 2 + 2.
  The beam energy is retained in the stream account and the two banks
  each conserve their own weight. The coupling reads the local score
  without affecting the beam. The joint map is a controlled product
  update. A single linear Ω isometry acting on arbitrary different
  incident states has not been derived.
* `running_exclusive` in `WindowRun` uses nonnegative gains k,j, onsets a,d
  with a+d ≥ 1 and k(7/10−a) > 1. In CL-288 long windows the scores
  converge to 7/10 and 3/10. For every sufficiently large b a fully
  discharged left bank is guaranteed from update 1+w(b) onward, while
  the right bank stays charged for every time. The update has no access
  to w. `running_cubic` takes both gains 10, both onsets 1/2 and
  w(b)=(b+2)³. The theorem supplies no explicit first sufficient b.
  `balanced_control` replaces the beat by the identity. Both scores
  are positive after the first pulse and both banks stay charged.
* `WindowBinary` and `WindowWitness` give a separate finite example,
  b = 0, both onsets 1/2 and both gains 512. The native survival factor
  e = 1/64 and the beat u = (−1/2,y), y = √3/2, are derived. At the
  first contact both scores are zero. At the next both equal 63/128.
  At the third the scores are 4095/8192 ∓ 63√3/16384. The proof uses
  the exact lower bound

  $$
  R_2-\tfrac12 =
    \tfrac e2\big[(1-e)(1+y)-1\big]
    \ \ge\ \tfrac e8=\tfrac1{512}.
  $$

  Indeed y ≥ 1/2 and e ≤ 1/8 imply (1−e)(1+y) ≥ 5/4.
  This suffices for complete right transfer. The mixed-time inequality
  keeps the left below onset forever. There is no partial release before
  update three. The identity of the winning side and the gain in this
  small-arity example differ from the large-arity example.

## What this establishes

The finite specimen exhibits an actual change of a charged Ω bank into
one persistent record, despite initially positive incident scores on
both sides. Exclusivity is a consequence of this preparation, the score
budget, the chosen detector law and the demonstrated margin. The
condition on the sum of onsets alone ensures at most one side. It
provides no existence guarantee. Lowering both onsets can give two
records. A narrow or broad transition region can change the number of
occupied ages.

The CL-288 stream here differs from the H6 block train. A comparison of
their measurement laws needs a separate bridge. The proof supplies no
stochastic quantum instrument, coupling to an actual photodiode, spatial
interaction with Dot's transport, physical time calibration, automatic
recharge or dissipative amplification. In particular it establishes no
Born frequency for independently heralded trials. Calling a record a
physical click still requires operational and experimental justification.

## Recheck

Lean 4.35.0, native project imports, no Mathlib bridge. With the
repository's active project olean directories on LEAN_PATH, from this
directory run

```sh
export LEAN_PATH=".:$LEAN_PATH"
for module in WindowGate WindowRelease WindowSpan WindowBooks WindowMachine WindowRun WindowBinary WindowWitness
do
  lean -j2 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit 1
  leanchecker "$module" || exit 1
done
python3 check_window.py
```

All eight modules passed these Lean and kernel checks. Per-theorem
`#print axioms` on all 82 public theorems returned only subsets of
`propext` and `Quot.sound`. This is an author-side check.

`check_window.py` independently executes the reduced arity-two
recurrence in rational pairs a + b√3. It advances the stream and both
local bank weights, including all ages. The decision path uses exact
fractions. For eight updates it checks the single right deposit at tick
three and both energy accounts. It also checks a static phase, onset
1/4 (two deposits), and gain 10 (partial transfer). These numerical
controls are finite checks. The script is separate from the kernel
proof and does not execute the completed infinite Ω vectors.
