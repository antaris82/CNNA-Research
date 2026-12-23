# The two live receivers

All declarations below are in `CNNA.PaperELive`. The two directions are `true` for the first component and `false` for the second component. Ages, path lengths, source indices and elapsed ticks start at zero.

## Which state changes

[Det14Step](Det14Step.lean) calls the existing H12 `PaperERegeneration.machine` on a single `Bench` with the original `recordStep`. During an enabled step the input to the two capture rotations is

$$
T x_t+\mathrm{atom}_{z}(f_t).
$$

Here $x_t$ is the **post-capture** field from the preceding step, $z$ is the origin and $f_t$ is the signed two-component output of the current rails. Both rotations and the protected shift act before H12 reads the bank. H12 still uses its existing contact and renewal laws. Each step consumes one pair of ready cells. The source, field and both receivers are advanced together by [Live14Device](Live14Device.lean). Neither the reference waveform nor a schedule is an argument of `receive`.

The sequence $f$ in the proofs is a way of specifying what arrived from the rails. The equality `drive_live` identifies this description with the receiver projection of the closed recurrence. `actual_receiver` identifies the actual tape created by this update with the H12 recurrence driven by the current captured bank. `local_finite` gives the energy of each arm, including unused cells. After the supply is exhausted the original machine freezes the entire bench, including its field. See [Det14Freeze](Det14Freeze.lean). Propagation claims about that bench state are restricted to the funded prefix.

## Why the preceding capture cannot alter an incoming amplitude

[Det14Incoming](Det14Incoming.lean) proves `input_cone` for both one-sided incoming regions by induction. At each step the backward characteristic moves one cell farther upstream, where a previous tap leaves that directed amplitude invariant. The same fresh atom is added in the captured and free evolutions. This proves equality at the tap **before** its rotation, including a zero-length path. We do not assume equality of the two fields after absorption.

[Det14Retention](Det14Retention.lean) proves that a new atom has zero projection on every old slot. The native step fixes the old slot test vectors, the tap preserves their coefficients, and the lateral shift increases each age by one. [Det14Drive](Det14Drive.lean) combines this with free flight. With $d_i$ the arm distance, age $a$ and available supply $l$,

$$
1+d_i+t+a\le l\quad\Longrightarrow\quad
\mathrm{read}_{i,a}(x_{1+d_i+t+a})=f_{t,i}.
$$

The result preserves signs and requires no pulse-spacing or gain hypothesis. [Det14Witness](Det14Witness.lean) specializes it to the actual live state in `actual_signed`. With the existing echo calibration, `flight_stamp` recovers the injection date $1+t$ in ticks by the observer projection minus the path radius and storage age. The echo is a calibration experiment. It does not fire a third detector in this run.

## What survives startup

For a quiet prefix $\delta$, assume that the following signed source samples agree with the reference emissions up to the time being compared. [Det14Replay](Det14Replay.lean) proves, for nonnegative receiver gain,

$$
\mathrm{used}^{\rm live}_i(\delta+t)
=\mathrm{used}^{\rm ref}_i(t)\mathbin{+\!+}\mathrm{Ready}^{\delta},
$$

where the rightmost cells are the oldest. The prefix theorem needs no future agreement. [Det14Transfer](Det14Transfer.lean) packages the two-arm result as `Tracks` for any single supply covering the comparison interval, with the exact clock depth and bank inputs. The source proof in `receivers` discharges the waveform and reserve hypotheses. Reference launches enter the proof only. Under the existing `Scheduled` theorem the live arms inherit settled slots, full counts and masses. [Det14Clock](Det14Clock.lean) transfers exclusive rises for every pair of consecutive completed blocks after the initial quiet block. It also proves that the common startup shift cancels out of corrected delays.

[Det14Record](Det14Record.lean) gives the reverse implication for an arbitrary stored H12 slot during the shifted comparison interval. Under the certified source gain, clean monitor record, existing receiver gain condition and an echo, `record_origin` identifies the unique row index from the observer time and age. It finds a nonzero signed sample at that age in the same captured bank and identifies the earlier source output as the rotated packet of its block. No settling hypothesis is used in this implication. A statement about a stored slot alone does not ensure that a slot is stored for every packet.

## Calibrated rates and their domain

[Det14Gates](Det14Gates.lean) and [Det14Counts](Det14Counts.lean) transfer the previous finite error estimates using the actual receiver trajectories. The tag indices are relative to the quiet prefix. The gate centers and bounded observations are both in the absolute clock, so that comparison with the earlier estimates subtracts the same $\tau\delta$ from both. `observations_eq` works for every candidate binary sequence. `live_from_test` requires the finite test and alignment of the supplied tag predicate. The jitter bound applies to each actual rise. It does not account for missing tags, dark counts, or an identification of the model's completed records with laboratory clicks.

## Finite operation at the unmodified source cadence

The quantifiers in [Det14Gain](Det14Gain.lean) permit a second operating regime. For each finite $n$, there is an integer gain bound depending only on $n$. Every larger integer receiver gain, including the bound, works with **all** geometries and padding functions when $\kappa\ge1$. Thus the divider can have length one. The gaps that remain in this case come from the source. For a specified real gain $K$ the direct sufficient conditions in `immediate_schedule` are $K\ge0$, $KP\ge1$, $\kappa\ge1$, and the existing `PaperEActivation.Spaced` margin certificate. That certificate covers indices through $n$ inclusively, which is sufficient for $n$ completed blocks.

[Det14Rows](Det14Rows.lean) classifies every input update before the terminal station time. The bank either stays constant or equals a calibrated early or late contact total $y=jP+x$, with $0\le x<P$ and $Kx\ge1$. For any potential old count $m$ the alternatives in [Det14Margin](Det14Margin.lean) are exhaustive.

* If $j\le m$, then $y\le(m+1)P$.
* Otherwise $j\ge m+1$ and $K[y-(m+1)P]\ge Kx\ge1$. The existing contact rule stores a full record immediately. Renewal keeps its lamp equal to one, so every waiting length passes the H12 row test.

For unchanged input the upper bracket on the preceding dose suffices. The resulting row tests imply `Scheduled` via `sufficient_variable`. The finite bound combines `finite_gain` and the positive-price bound by a maximum. This allows removal of the extra time divider at the price of gain selection for a finite run. No single gain valid for unlimited horizons follows.
