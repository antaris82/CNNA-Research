# A strict failure of the local deficit bound on the captured H12 train

## Statement and assumptions

The main endpoint is `CNNA.PaperEBreach.native_pair_witness` in `BreachPair.lean`.
For any existing node, capture site, lamp site and geometric parameters
\(x,d\), it witnesses a native pair of transports. The same record operator
\(V\) preserves the energy pairing and serves both settings. With \(l=x+d\)
the respective source offsets and A/B delays are \((0,l,l)\) and
\((-d,x,l+d)\). The more general `both` accepts the two
`Captures` conclusions directly. No floor, trigger, deficit or
counter history occurs among its hypotheses.

The experiment uses the existing ideal preparation, four programmed blocks,
the coupled capture operator, the H12 machine, the existing price \(P\),
\(K=\mathrm{kappa}(2)\) with \(KP=2\), and self-contact gain \(\kappa=2\).
The machine is initialized once per setting with the launch vector and fresh
ready supply. For arm delays \(a,f\) the stock has length
\((17+a)+(17+f)+r\), where \(r\) is arbitrary. This convenient upper bound
is sufficient. No claim of minimal supply is needed. The settings use one
machine trajectory each. All snapshots of both arms in a given setting use
the same initial state. The proof of pairing preservation concerns the
record operator \(V\). H12 still specifies how the state-dependent
controls are selected.

The local final contact is at \(16+\text{delay}\). One more local tick
leaves the dose unchanged and includes a self-contact. In the delayed
setting the two local endpoints need not be simultaneous.

| Arm | Normalized dose after four blocks | Started / full at local final contact | Started / full one tick later |
| --- | --- | --- | --- |
| A | \(1<W_A<2\) | 2 / 0 | 2 / 2 |
| B | \(2<W_B<3\) | 2 / 2 | 2 / 2 |

Here `Tally` classifies each lamp as zero, strictly between zero and one,
or exactly one. A positive lamp counts as a start. A lamp equal to one
also counts as full. `tally_unique` proves that the two totals are unique
whenever the classification is available. The theorem supplies that
classification on the displayed states, bypassing any demand to decide
equality of arbitrary real numbers. `FullSlots` separately witnesses
stored records. Its skip constructor alone would only yield lower bounds.
None of these definitions identifies a record with an experimental click.

## Why A starts a second cell

Let \(W=Y/P\) be the normalized cumulative dose and let
\(M\) denote the sum of the lamps in the current tape. The fresh contact
reads \(z=2(W_{\rm new}-M-1)\) before the old cells update. Write
\(f(z)=c(2-c)\) with \(c=\mathrm{clamp}_{[0,1]}(z)\).
Use \(W_e,W_l\) for the early and late doses of the fourth block.

1. The pre-early tape is dark because the actual drive is nondecreasing,
   \(W_A(3)<1\), and the ready mode remains dark on nonpositive control.
2. The exact bounds are \(1<W_e<2\), \(0<z_e=2(W_e-1)<1\) and
   \(1<4y_e,\ 2y_e<1\) for \(y_e=f(z_e)\).
   Immediately before the late contact, \(J=1\) and \(M=y_e\).
3. The next dose satisfies \(1<W_l<2\) and
   \(1<2z_l,\ z_l<1\) for \(z_l=2(W_l-y_e-1)\).
   Thus both doses lie in the same integer bin but
   \[
       M+1<W_l,\qquad
       J+1-W_l=2-W_l<1-M=D_{\rm old}.
   \]
   The target upper bound fails strictly on this trajectory.
4. The late lamp starts partially. The old lamp remains partial because
   its gap is multiplied by the positive square \((1-2y_e)^2\).
   Both lamps now exceed one half. At the next silent tick both become
   stored, and the total mass already exceeds one before this tick, so
   no third cell starts.

## Proof map and checks

- `BreachBits`, `BreachRatios`. Exact binary signed pairs represent
  integer multiples of elements of \(\mathbb Q(\sqrt{7})\).
  The raw prefix recurrence adds the actual rotor input and rescales
  by sixteen. `raw_ok`, `pe_ok`, `pl_ok` connect it to `acc` and
  `earlyInput`. The polynomial for the first lamp is evaluated only
  after proving its control lies in the unclipped range. Strict sign
  certificates use a one-unit numerator cushion at positive denominator.
- `BreachCells`, `BreachStages`, `BreachCount`. The H12 ready state,
  charge, recoat and actual lamp formulas give the full tape shapes,
  including the dark tail. The count and mass comparisons use these shapes.
- `BreachTrain`, `BreachLive`. The capture equality and the coupled-machine
  realization theorem give consecutive snapshots from a single supply.
  `captured_live` traces the exact partial early slot into a stored slot of
  age two, identifying its state with the two-step H12 orbit.
- `BreachBData`, `BreachRest`, `BreachSecond`. Independent binary
  certificates for the B drive locate its two starts at the late contacts
  of blocks two and three. The first is full within one recontact, the
  second within two. The complete prefix survives all intervening ticks
  and the fourth block. These steps use the same local update as A.
- `BreachPair` uses both drives on one trajectory. `pair_settings` specializes
  a given native transport. `native_pair_witness` supplies its existence
  using `common_capture_exists`.

Build order is the order of the modules above. With the upstream oleans on
the search path, run `lean -j2 -DwarningAsError=true -o M.olean M.lean` for
each module M and `leanchecker --verbose` on those module names. All eleven
modules passed these checks under Lean 4.35.0. The axiom prints for
`captured_live`, `native_pair_witness` and `tally_unique` list
`propext` and `Quot.sound`. The branch uses no Mathlib bridge.

The failure is finite and specific to the stated H12 contact timing,
preparation and gains. It defeats a universal guard claim for this machine.
It does not establish a failure for every local mechanism or a rate theorem
for infinite runs. In particular, two full A slots after the additional
tick cannot be used as evidence for two photons.
