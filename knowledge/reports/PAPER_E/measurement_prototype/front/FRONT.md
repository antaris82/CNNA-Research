# First arrival and two-arm transport on the CL-291 operator

All declarations below are in `CNNA.PaperEFront`. A fixed `p : OmegaNode TreeN.zero`
and a fixed `c : SixArm.Site` give two orthogonal coordinates per integer cell.
The coordinates are the original Haar pairings in `OmegaCellTreeN.cell`.
The chart on the two arms is part of the model. Its signed address map and
inverse are those of `TreeCellCoordinates`. The time unit is one complete
two-layer word. The carrier is `OmegaHaarNamedEnergyCompletion p`.

## What is input

- Choose two unit rotations \(z,v\), a source cell \(j\), a preparation, and the
  probes. A probe reads a fixed cell or one of its components at successive
  steps. Coordinates, launch and readout sites are specified by this procedure.
- `Native` retains *all* conclusions of `CellGlobalOrbit.autonomous_exists`,
  including the inverse, preservation of squared distance, the limit of finite
  words, its coordinate law and uniqueness among maps with that limit.
  Each existence proof takes its operator from this theorem. The results need
  no invariance assumptions about an auxiliary lattice evolution.
- The cases below use different parameters of this same family. Claims
  comparing their observations keep those choices explicit.

## Arrival from a point source

Write \(f_t(i)\) for the readout at \(j+i\) of the orbit of
\(\operatorname{atom}(j,q)\). Let \(Mq\) denote rotation by \(z\) of \(q\).
For \(d\ge 1\), put \(g_d=v_1(v_1z_1)^{d-1}\), with components numbered 1 and 2.
Then `outside` and `fronts` give

\[
 f_t(\pm d)=0\quad (t<d),\qquad
 f_d(d)=(g_d(Mq)_1,0),\qquad f_d(-d)=(0,g_d(Mq)_2).
\]

The support estimate uses the existing finite-speed theorem after proving
translation covariance of the step. At a leading cell only one predecessor
can contribute. Substitution in the two original layers yields `front_step`,
then induction gives the power of the transmitted coefficient. This argument
does not suppose non-cancellation in the interior.

For \(q=(1,0)\) and \(z=v=\operatorname{coin}(b)\), the inverse CL-104
two-tick rotor, `native_outlet_amplitude_pos` and `cl104_beta_ne_zero` give
the two nonvanishing factors for **every** arity index \(b\).
`first_iff` and `distance_exists` include the origin and establish

\[
  \operatorname{First}(j,i,n) \iff n = |i-j|.
\]

Here `First` means the *whole cell* is zero before step \(n\) and nonzero at
step \(n\). One operator suffices for all launch and receiver positions.
`native_exists` specializes this to two different flight distances in one run.
No later absence of returns is claimed.

Three checks constrain the interpretation.

1. `undetermined_position` translates source and probe by one cell and proves
   equality of the entire readout history. A reading can determine a distance
   without identifying absolute sites.
2. `trapped_exists` uses \(z=(0,1),v=(1,0)\). Two steps negate the cell
   profile. Every point preparation remains within radius one for all time.
   Finite speed and reversibility alone give no remote arrival.
3. `attenuation` computes the sum of the two squared cell norms at their
   respective leading edges at equal distance \(d\) for the native rotor.
   With \(\rho=\mathrm{cl104A}(b)^2\), it equals \(\rho^{2d-1}\).
   `binary_attenuation` specializes to \(\rho=1/64\) at \(b=0\).
   `edge_limit` uses `CL160NativeOutletLimit.fixed_tail_limit`.
   `both_below` proves that for any two fixed strictly positive thresholds,
   both weights are eventually below their own thresholds at first arrival.
   This bound concerns an instantaneous observation. Accumulation, later
   arrivals and amplification require separate analysis.

## Exact transport of a finite train

Choose \(z=v=(1,0)\). In the original word, the two gates still rotate by
opposite quarter turns, pairing different cells in the second layer.
`transport` and `ballistic_exists` give, for every initial vector,

\[
  f_t(i)=\big((f_0(i-t))_1,(f_0(i+t))_2\big).
\]

For an inclusive horizon \(J\), `shifted` loads \(q_0\) at \(j\). For
\(1\le n\le J\), it loads \(((q_n)_1,0)\) at \(j-n\) and
\((0,(q_n)_2)\) at \(j+n\). The two incoming components meet at \(j\) at
step \(n\). `shift_pair` proves that the inner product of two such states at
one launch site is \(\sum_{n=0}^J q_n\cdot r_n\), including the exact energy
when \(r=q\). Each component is counted once.

`shift_deliver` proves that for arbitrary distances \(a,d\) the pair read
from the outgoing right component at \(j+a\) at step \(a+n\) and the outgoing
left component at \(j-d\) at step \(d+n\) equals \(q_n\). `shift_early`
proves silence of each outgoing port before its delay. `shift_delivered_out`
proves silence after the last sample. An incoming component may already be
present in the same cell. The preparation encodes the train on both sides.
It provides transport, with no autonomous creation of this sequence by a
point source. It also supplies no trigger, absorption or click criterion.
A physical placement of receivers, a clock scale and a link to laboratory
coordinates require additional identifications.

## Checks

Build `FrontArrival`, then `FrontDistance` and `FrontTrain`, then
`FrontAttenuation` and `FrontShift`, with the CL-291 and project imports
resolvable. The five modules compiled on Lean 4.35.0 with warnings as errors.
Replay from imports succeeded for all five. Axiom probes on their 46 public
theorems reported only `Quot.sound` and `propext`.

Run `python3 check_front.py` for a separate, finite exact calculation using the
on-site quarter-turn composition and the offset gate of the original word.
It uses fractions in \(\mathbb Q(\sqrt 7)\), both signs of the binary transverse
component, three launch sites, 16 steps, the trapping control and a six-sample
train. The first four joint front weights are \(1/64\), \(1/262144\),
\(1/1073741824\) and \(1/4398046511104\). This computation tests the coordinate
equations and signs independently of the closed formula. It does not construct
the completion or check an experimental interpretation.
