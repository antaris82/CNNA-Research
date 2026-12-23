# Which clock measures the lag?

[Manuscript](../CNNA_Two_Channel_Measurement_Prototype.pdf) · [Trial design](../heralds/README.md) · [Noise models](../noise11/README.md)

All statements below refer to `CNNA.PaperEClock`. Import `Clock11Gate` to obtain the seven modules. They use the existing H12 machine, ballistic transport, register projections, response cone, marked Lorentz space, duration and gate definitions. The regularity assumptions on the source, the readout and the choice of a stationary laboratory frame remain explicit.

## Three different observables

1. **Elapsed rounds.** In [Clock11Bank](Clock11Bank.lean), `runAt` evolves one finite preparation with a common reserve for both receivers. The depth of each receiver's used tape equals the number of rounds throughout the available budget (`read_clock`). This reads the receiver configuration, including cells used during silence. It assumes access to that tape. The H12 update and its supply of fresh cells are part of the apparatus model.
2. **Completed blocks.** The inputs accumulated in the two protected banks at their respective flight-corrected checkpoints sum to $kW$ after $k$ blocks. For every Lorentz transformation $Λ$, their individual values equal the two screen readings of $ΛX_k$, where $X_k$ is the actual integrated register response (`bank_projection`). Their sum is $g(ΛX_k,Λe_0)$, with the unit vector $e_0$ obtained by averaging the opposite null rays (`both_read`). The same decomposition recovers the existing rotor timing relation and the offset in each arm (`two_clocks`). These are cumulative input weights. A silent row costs an elapsed round and adds zero weight.
3. **Completed records.** [Clock11Pair](Clock11Pair.lean) reads a unit increase in stored mass between consecutive late checkpoints. Under `Scheduled`, the masses equal the exact integer counts with full cells and the prescribed ready remainder. `fullRise_iff` proves agreement with the ideal event for every available comparison. The first comparison uses the checkpoints after one and two blocks. These observations locate a record within a block. Its microscopic completion can be earlier than the checkpoint.

## Geometry and scale

Write $d_t$ for the number of inserted silent rounds after source row $t$. Four source rows form one block. Let $C_d(t)$ denote the machine round after processing $t$ rows including their pauses. In [Clock11Duration](Clock11Duration.lean) the delay between aligned checkpoints is

$$
S_d(k,l)=C_d(4(k+l))-C_d(4k)
=4l+\sum_{t=4k}^{4(k+l)-1} d_t.
$$

Put a receiver at a stationary position $x_i$ and represent a sample with tape depth $t$ by $z+Λ(t,x_i,0,0)$. Project the displacement from $z$ onto the transported observer $Λe_0$. Subtract the arm's propagation delay. The resulting difference between A after $k+l$ blocks and B after $k$ blocks is exactly $S_d(k,l)$ (`delayed`). On either single receiver's worldline the squared interval is $S_d(k,l)^2$ (`duration`). This last identity applies to **one** receiver. Subtraction of aligned clock readings across two receivers is a different operation. Positions and the rest-frame embedding are the same conventions as in the marked-space calculation. They are not inferred from a click sequence.

For a nonempty ideal train the first positive input bank occurs at flight delay plus $1+C_d(2)$ on each arm. [Clock11Zero](Clock11Zero.lean) proves uniqueness and availability (`first_iff`, `pilot_saved`). Subtracting these local pilot timestamps cancels the flight offsets in the measured difference, even with unequal paths (`pilot_delay`). This procedure needs the first positive input to be observable. It does not generate a source herald.

[Clock11Scale](Clock11Scale.lean) identifies the existing two null coordinates of a boosted duration stamp with twice the screen extraction of the corresponding time-axis vector under the lifted 3+1 boost (`same_stamp`, `actual_stamp`). The factor two follows from the screen convention. The response-cone interval of two stamped snapshots on one arm equals $(τ S_d(k,l))^2$ (`rest_duration`). Every additive conversion $f$ of machine rounds has $f(t)=t f(1)$ (`one_factor`), so one common calibration $τ=f(1)>0$ suffices for the pilot-corrected measurement (`calibrated`). Additivity, a common unit and its SI value remain empirical assumptions. Neither the causal order nor a quoted 1 ns coincidence window establishes $τ=1$ ns. If that convention is adopted, one round lasts 1 ns.

## How long is a lag of 100 or 752?

For the constant two-contact preparation with $E$ silent rounds after each contact the period is $P_E=4+2E$. The delays are $100P_Eτ$ and $752P_Eτ$. In particular, if $E=7$ and $τ=1$ ns, they are 1.8 µs and 13.536 µs. Those numbers specify a schedule. They are not observed herald spacings. In this case `synchronized` ties the delay in rounds times $W$ to $P_E$ times the measured bank increment and the corresponding Lorentz projection of the register segment. Variable schedules use the sum above, generally different at different starting blocks.

[Clock11Pace](Clock11Pace.lean) proves two ways to slow down the finite train.

- For fixed $n$, $K≥0$, $KP≥1$ with $P$ the receiver price, and $κ>1$, there exists $D$ **before** choosing the requested spacings $L_k$. Appending silence after the last row of each block realizes $\max(4+2D,L_k)$ and preserves the scheduled full records (`any_pace`). `slow` also permits any sufficiently large constant two-contact pause.
- Given certified row tests and $κ≥1$, increasing the pauses preserves those tests. Starting with any such schedule, `pace_rows` yields $\max(S_d(k,1),L_k)$ exactly. A requested separation shorter than the certified base time is lengthened. Unchanged spacings require $L_k≥S_d(k,1)$ at every prescribed block.

The construction uses predetermined spacings. The proof gives no fixed padding for every horizon and no autonomous source of random heralds. A mean spacing cannot certify a minimum.

## Selection and timing errors

The exact delay is injective in the lag for fixed anchor (`span_inj`). `timedPair` searches for a later A rise whose aligned time difference matches the prescribed delay from the B rise, allowing zero lag. `pair_iff` identifies the result with the ordered event indicator. `select` transfers any coded frequency and `timedLimit` transfers its limit. For a required precision and sufficiently large sample size $M$, one can choose sufficient padding for a finite run of $M+J+2$ blocks covering lags up to $J$. The padding may depend on $M$. This concerns frequencies per eligible anchor, not rates per second of one stationary instrument.

[Clock11Gate](Clock11Gate.lean) uses a separate window for each endpoint. If every block spans at least $B$ rounds and each corrected timestamp of an actual rise lies within $ρ$ of its checkpoint, the strict inequality $2ρ<Bτ$ gives disjoint windows (`separated`, `single`). Searching all observed rises then recovers exactly the desired pair (`hit_iff`, `jitter_pair`). Always $B=4$ is available. If a separate latency certificate puts each completion between a checkpoint minus one round and the checkpoint, a window centered half a round early has radius $τ/2+ε$ for measurement error bounded by $ε$ (`center`). Thus $ε<1.5τ$ suffices when $B=4$. The one-round latency bound is **not** a consequence of `Scheduled`.

The timing theorem presumes every record in the search is an actual rise and every such rise is timestamped. Missing heralds, additional detections, loss, source disorder and uncertainty in the pilot or the clock rate need separate controls. A constant offset can be removed with the pilot. Residual offsets and drift have to fit the combined error budget over the chosen run.
