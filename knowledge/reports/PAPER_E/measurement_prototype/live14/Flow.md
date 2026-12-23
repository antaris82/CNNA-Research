# Signed transport and its energy account

All results below belong to `CNNA.PaperELive`. The two-component readout uses the original ordering of the oriented cell coordinates. The first coordinate propagates towards the positive station and the second towards the negative station. The detector label `true` denotes the first coordinate in this convention.

## Evolution and causality

`Flow14Wire` defines the injection

$$
  I(x,v)=T x+\operatorname{atom}(z,v).
$$

Here $T$ is the existing ballistic operator in `Setup`. The initial transport state vanishes. The reference field `beam` has no taps. The receiver state `caught` also applies the two capture rotations and the protected record shift at each step. An input stream in these lemmas is an index for proving identities. In the coupled device the live state emits the next sample. The update receives no future samples.

For any signed input $f$, station $i$ and distance $d_i$, the theorem `flown` in `Flow14Flight` proves that sample $f(t)_i$ arrives at step $1+d_i+t$. The station is dark through step $d_i$. This includes $d_i=0$. The proof moves one characteristic at a time with the existing `PaperERadar.read_field` and the address addition law. A separate induction proves that past injections cannot refill an incoming characteristic at the source. The detector result `signed_history` transfers this to the two protected stores with the correct signs and ages.

## Pairings and normalization

The free and tapped fields satisfy identical bilinear identities. In the notation $X_f$ for either state, `wirePair` and `caughtPair` give

$$
  \langle X_f(t),X_g(t)\rangle=\sum_{j<t} f(j)\cdot g(j).
$$

The tapped identity needs the actual coupled incoming cone. In `Flow14Capture`, `launch_equal` evaluates each incoming coordinate of `input_cone` back at the launch site. This proves that the newly written atom is orthogonal to the field transported from the preceding step. The two capture rotations and the storage step preserve the pairing. These statements compare streams on the same transport setup. They give no common linearity assertion for the nonlinear detector update.

In `Flow14Prices` the two calibrated emissions are derived from the signed protected write amplitudes in the theorem `prices` in `TrainBalance`. The register dose of one amplitude is twice its squared norm. The injected energy is its squared norm. Hence the weights relative to the source norm are

$$
 w=c^2+c^6=3033/4096,\qquad 1-w=1063/4096,\qquad c=-3/4 .
$$

The theorem `weight_exact` in `Flow14Weight` proves the equivalent cross-multiplied identity $4^6 w=3^2(3^4+4^4)$. For the ideal source vector of squared norm two each packet puts $3033/2048$ into the tapped transport system. Its two emissions may be separated in time. `out_norm` excludes an interference term by the no-overlap theorem for the launch sequence. This argument depends on spacing. The residual channel in the device is an explicit realization of the remaining budget. Its physical role has yet to be established.

The theorem `dosimetry` in `Flow14Total` identifies twice the tapped energy at step $t$ with the sum of the two deposited doses sampled at $d_i+t$. At a completed calibrated prefix `prefix_charge` gives the energy $3033k/2048$ for $k$ packets. This uses the Lorentz readout identity `both_read` for the two banks. No equality of laboratory measurement times is assumed.

## Exhaustion

For $n$ available pilot contacts, encoder parameter $b$ and divider $m$, `Flow14End` proves that raw output vanishes from $mn$ onwards under the finite pilot gain bound. The proof uses the actual edge criterion and the supply agreement. The two emission delays are bounded by the minimum allowed separation $4+2b\leq 4m$. From the conservative cutoff $m(n+4)+(m-1)$ onwards every emitted row is zero and the injected energy remains constant. `buffer_exhausted` additionally shows that both rails are empty. With the recovered event data, `all_sent` and `final_charge` identify the earlier or equal closing point from the actual schedule. These results concern a finite source. No stationary infinite supply is presupposed.

## The two delay lines as Ω states

`Flow14Lift` uses one copy of the Ω energy space per occupied slot. A pair of rails of lengths $2$ and $b+3$ is represented by two bounded sequences. Slots beyond each end are zero on the reachable subspace. The real pair $v$ in a slot is embedded as $\operatorname{atom}(z,v)$ and recovered by $\operatorname{cell}(z)$. The slot map preserves the real pairing (`slot_pair`). The finite direct sum of slot energies is exactly the waiting budget (`lift_waiting`). The identities `lift_blank`, `lift_encode` and `lift_launch` intertwine initialization, one update, and the two readouts. This is a realization on a product of the existing Ω carriers. No theorem packs the whole device into a single spatial cell or identifies this shift with the free ballistic operator.
