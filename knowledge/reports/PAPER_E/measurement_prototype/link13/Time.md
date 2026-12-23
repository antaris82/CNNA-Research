# Echo ranging and the source date of a stored record

The seven modules use Lean 4.35.0. Import `Time13Frame` and open
`CNNA.PaperERadar`. The chain starts at `Clock11Scale` and uses no Mathlib
bridge. The model has a fixed one-dimensional transport axis in the marked
Lorentz space. It retains the full receiver tape, including partial releases.

## Main implication

Fix a `PaperEClock.Setup` with its ballistic operator, source cell, two tap
cells, receiver site and gains. Let $n$ be the number of blocks and $d(j)$
an arbitrary nonnegative integer pause after sample $j+1$. Put
$C(0)=0$, $C(j+1)=C(j)+1+d(j)$. The flight lengths in ticks are $D_A=r.a$
and $D_B=r.b$. The source is the existing finite ideal train, prepared with
these pauses. For either channel $i$, let $e_i$ be the observed round-trip
time in the calibration run below. In the receiver run read a stored slot of
age $a$ at tape depth $t$, with $t$ inside the available supply. For
$K\ge0$, $KP\ge1$, where $P$ is the existing record price, `from_record`
gives **a unique** $j<\mathrm{tick}(n)$ such that

$$
\underbrace{g(X_t-z,\Lambda u)}_{t}
 -\frac{e_i}{2}-a=1+C(j),\qquad
 f_i(1+C(j))\ne0.
$$

Here $u$ is the apparatus observer, $X_t$ the receiver event in the
translated Lorentz frame, and $f_i$ the corresponding component of the
propagated initial wire at the source cell. The hypotheses contain no source
sample index, scheduling certificate, lower bound on the regeneration gain
or assumption of immediate saturation. The source index labels an input
sample. A block, an accepted pilot and a coincidence are different objects.

Subtracting only the flight time leaves the sample time **plus** the local
age. This includes any waiting after full storage. To date a first completion
one needs its actual age at that completion. A single terminal observation
alone does not supply that information.

## Proof map in dependency order

| Module | Key statements and scope |
|---|---|
| `Time13Beam` | `advance` transports a single occupied travelling mode by the existing CL-291 operator. `passes` leaves its cell data unchanged when the mirror lies elsewhere. `bounces` reverses its direction at the mirror. |
| `Time13Echo` | `radarStep` is the same local quarter turn followed by the same ballistic transport at every step. `isometry` preserves the full energy pairing. `outward`, `returning` and `transfer` determine the response in the opposite direction at the launch point. The response is zero except at $2D_i$, where it equals the signed input amplitude. `echo_iff` uses nonzero return of a unit probe as the sole echo test. |
| `Time13Input` | `flight` identifies the incoming component with the source-cell field at the retarded time. `deposited` and `stored_input` recover cumulative received dose at every step. `startup` proves that the flight contributes a tape of ready cells at nonnegative gain. |
| `Time13Shift` | `receiver` reconstructs the full tape from the source-cell history plus the unused ready tail. `history` identifies the actual slot with the orbit of its seed after any number of local steps. `first_stored_iff` and `unique_age` transfer and uniquely identify a first completion when it exists. |
| `Time13Trace` | `classified` rules out a nonzero sample in a pause or after the train. `source_bound` uses the actual transported train and its dose ceiling. `no_spurious` uses the H12 lag bound to show that a zero input creates a ready slot which stays ready forever under renewal. This result uses $KP\ge1$. |
| `Time13Decode` | `origin` excludes slots from the unused tail as well as dark seeds. `decode` derives the nonzero source sample and its exact orbit from any stored slot. `date_inj` uses the padding pointer to prove uniqueness. |
| `Time13Frame` | `measured` identifies half the echo time with the one-way flight length. `radar` proves both leg intervals null and the source interval squared equal to $e_i^2$. `from_record` gives the displayed formula in any frame with the observer transformed too. `first_bank` recovers the first nonzero bank input at source time $1+C(2)$ for $n\ge1$. |

The calibration operator is fixed, independent of the echo time. At each
integer time the return mode is read **after** the local gate and **before**
the next propagation. Zero distance gives an immediate return. The mirror
occupies the same path address as the receiver in a separate calibration
run. The receiving run uses the existing capture operation there. Both use
the same transport law. The local mirror, ballistic choice, time-independent
paths and prepared waveform remain explicit model choices.

## Relation to the earlier clocks

* `ResponseCone.boost_interval` acts on the two null components.
  `RelativeClock.null_clock_product` relates the two mode readings to the
  squared comparison rate. For a profile, `PacketTime` gives an additional
  spread term. `lift_action` in namespace `PaperEScreen` embeds
  the two-component boost in the marked four-space. `NullScreen` supplies
  its metric and null directions. This identification alone fixes no duration.
* `PaperEClock.read_clock` reads receiver depth within the available budget.
  `actual_stamp` connects this same depth to the boosted null pair, with the
  half-null normalization of `extractPair`. `two_clocks` and `synchronized`
  relate the paired bank readings and the source timing observable at row
  endpoints. The latter requires constant padding. The present slot theorem
  works between row endpoints and with variable padding.
* `PaperEPilot.duration` uses past-cell depth and the same observer formula
  for the pilot. Its raw step index and the receiver's padded sample date
  require a clock relation to identify the two physical processes.
  `BornClock.two_times` compares limits along two observation schedules.
  It does not synchronize these clocks.
* The older `MemoryDuration.additive_duration_zero` obstructs a duration
  based only on the indicated pair data. Here the tape ages and directed
  return mode are extra observations. `PaperEClock.one_factor` and `units`
  reduce additive conversion to the duration of a single tick. Identifying
  that duration with a laboratory unit requires calibration.

The null embedding is along one axis. A flight time measures optical delay.
Geometric detector separation in a fibre layout needs independent path
geometry and propagation speed. A coincidence window alone cannot determine
the tick duration. No laboratory click, herald efficiency, random emission
process, detector dead time, or Lorentz action on the discrete dynamics is
inferred from the echo. A missing age readout, dispersion or extra reflection
latency would each change the experimental inference.
