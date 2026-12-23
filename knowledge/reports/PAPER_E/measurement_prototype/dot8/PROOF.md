# H13 and the terminal interferometer

Five Dot modules were checked against the supplied archive. PortController
and clock_check.py are additional independent checks. The Lean files use the
existing Paper E imports and the frozen mirror sources. Lean 4.35.0 was run
with warnings as errors, followed by kernel replay. The central statements
reported only `propext` and `Quot.sound` under `#print axioms`.

## What the service rules imply

* **DotServiceFirst.** Given an exact representation of the current mass,
  a successful bounded poll finds the earliest permitted delay. Successful
  search budgets agree. This assertion alone supplies no successful budget.
  ServiceProgram.next_poll treats availability for the captured input.
* **DotServicePort.** The current lamp test requires its exact value. During
  service of an active cell, a positive test ensures storage after renewal.
  The selected port passes the incident unit mode to an orthogonal outgoing
  mode. A negative test holds the input. Each fixed branch preserves the
  pairing. The test on the lamp alone omits the separate no-start case
  where the sample needs zero extra ticks.
* **DotServiceBudget.** Assume a completed H13 service history, nonnegative
  gain K with KP at least one, zero initial dose and increments in [0,P].
  If t samples have been served by tick u and the stored count is M, then
  u is at least t + M. Even a fresh cell that is already full pays one
  hold tick under this release convention. At the two corresponding
  service indices for k+1 captured ideal blocks the sum of excess ticks is
  at least k. Thus for k > 2B one of those excesses exceeds B. This is a
  buffer obstruction if each arriving sample needs a separate slot until
  served and each input continues at one sample per processing tick.
  The two service indices need not be simultaneous.
* **DotServiceWindow.** For any two completed service histories of the same
  admissible dose sequence, the residual Y − PM lies between 0 and P at
  each endpoint. Consequently |ΔY − PΔM| ≤ P. No stationarity is needed.
  Neither a physical duration nor a stochastic response law follows.

## Four inputs exclude one additive controller

`CNNA.PaperEPortController.impossible_omega` concerns a joint map on two
copies of the established Hilbert space with additive pairing. Let x,y
be arbitrary fixed control inputs. Require the exact hold branch on
(0,x),(e,x) and the exact release branch on (0,y),(e,y), with e the same
normalized incoming mode. No conditions are placed on the outgoing control.

Each branch separately preserves distances. On each side of the four
inputs, the output port therefore uses the entire squared distance between
the zero and unit inputs. The two auxiliary outputs on that side must
coincide. Across the two sides the total squared distance must then have
the same auxiliary contribution for both inputs. But the port contribution
changes from zero to two, since hold and release send e to orthogonal
unit modes. This contradicts joint isometry. The general theorem
`impossible` needs only the indicated zero-distance laws for the auxiliary
space. This rules out exact reuse of these two settings on the stated four
inputs. The actual history may correlate control and signal and omit some
of those inputs. Tensor product control, approximate routing and a change
of the port outputs are outside the theorem.

## Finite local index comparison

Run `python3 clock_check.py` with Python 3.9 or later. This standalone
integer interval calculation checks the earliest H13 release at KP = κ = 2.
It compares the entire lists at 96 and 192 fractional bits and rejects
ambiguous comparisons. At positive normalized excess u the fresh lamp is
1 − max(0,1 − 2u)². During the hold its update is
1 − (1 − h) max(0,1 − 2h)², increasing on [0,1/2] and constant thereafter.
The early and late doses follow two zero samples in each block. Block,
sample and local tick numbers start at one with no propagation offset.

For 6,000 blocks the counts are 2,999 and 3,000, with 5,451 and 4,933
extra ticks. The maximum wait is seven on either arm. A lamp is already
full at admission in 409 and 407 instances. The first equal indices are
89 for both first saturation and service completion. A accepts sample 4
of block 18 and B accepts sample 3 of block 19 at their local index 87.
The two definitions give 290 and 285 equal-index pairs respectively.
All integer offsets from −4 to 4 give pairs for both definitions. Every
block after the silent initial block still contributes exactly one record.
These are finite calculations on local indices. No laboratory coincidence
is inferred.

## Terminal choice

DotDelayedChoice uses the existing balanced input rotation. The terminal
setting is absent from the upstream orbit by construction. The full
readout includes the residual bank. With the second mixer absent the two
weights are 1/2. With the mixer active, unit phases z,q and distinct read
ages, they are (m ± Re(qK))/2 for aperture mass m and overlap K. With z = 1
the full aperture and q = ±1 give opposite dark outputs. A single occupied
path per slot removes the interference term in this representation.
This checks mode weights. No event process, schedule for a physical choice,
or spacelike separation of that choice is established here.
