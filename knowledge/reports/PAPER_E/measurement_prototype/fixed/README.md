# D1. Dose tracking and a band without full releases

All five Lean modules are in namespace `CNNA.PaperETracking`. They use the original protected roll. The results concern the model's normalized lamp projection.

Let \(C=\|q\|^2/2\), \(P=3033/1024\), \(D(q)=P(256/337)C\). Here \(K\) is the native gain and \(KP\) is dimensionless. Assume the prepared finite train, ordinary empty tapes and enough fresh pairs through the observation time. For the two transport settings use the existing `Native` hypothesis. The single-arm theorems use its `Captures` consequence. No spacing, initial complementary counter residues, or assumed integer update are required.

1. **DriveWindow** generalizes Dot's ideal train estimate to arbitrary port data. The two nonzero contact fractions are \(81/337,256/337\). The arm deposit is at most \(C\) by norm preservation. The four-phase split, silent prefix and finite tail give \(Y_0=0\) and \(Y_t\le Y_{t+1}\le Y_t+D(q)\) at the receiver. This is `drive_window`.
2. **GainBridge** uses Claude's `bench_tracking`. For \(D(q)\le P\), \(K\ge0\), \(KP\ge1\) every actual snapshot satisfies \(M_iP\le Y_i\le M_iP+P\). Once both arms have received the train of \(n\) blocks, \(M_A+M_B\le nC\le M_A+M_B+2\). See `captured_tracking`, `captured_final`, `outcome`, `ideal_settings` and `refined_settings`. The ideal has \(C=1\). For any formal long-window refinement the dose condition holds eventually, with an index independent of train length, delays, gain and reserve.
3. **Subcritical** and `captured_gap` strengthen Dot's unit-gain obstruction. Before the new release,
   \[
   x=Y_{t+1}-(M_t+1)P\le Y_{t+1}-Y_t\le D(q).
   \]
   When \(KD(q)<1\), clamping \(Kx\) gives \(\chi\le KD(q)\). The fresh weight is \(1-(1-\chi)^2\) by Dot's cell identity. Claude's roll invariance propagates the bound to **every used cell**,
   \[
   \ell+(1-KD(q))^2\le1,\qquad \ell<1.
   \]
   Thus \(1\le KP<337/256\) suffices on the ideal trajectory. For any fixed gain strictly in this range, `refined_gap` extends the exclusion to sufficiently fine long-window preparations. This supplies a uniform gap for each fixed preparation and gain. A separate [interval proof](../numerics/Band.md) brackets the true onset more tightly.
4. **ArmRate** compares initial segments of different lengths at each of the four phases. Starting from the dark pre-arrival segment, the mass recurrence gives identical mass at matched times. `retarded_output` identifies the newly exposed Ω cell itself at tick \(t+a\) with the reference output at tick \(t\), when \(t+1\le4k\), for every train of \(n\ge k\) blocks and arm delay \(a\). `snapshot_mass` and `actual_sum` identify mass after \(4k+a\) ticks with the common prefix sum. The port potential identity gives the following discrepancy and limit in `arm_deviation` and `arm_rate`,
   \[
     |M_i(k)-kC/2|\le1+2C/\sqrt7,\qquad
     \lim_{n\to\infty}\frac1n\sum_{k<n}(M_i(k+1)-M_i(k))=C/2.
   \]
   This limit refers to compatible finite prefixes at fixed \(q,K\). Each finite realization budgets its own source and ready supply. Full-release counts can vanish identically throughout the positive-rate regime described in item 3.

The gain law, price coupling, supplies and physical interpretation are separate obligations. Regenerating older cells changes the recurrence used here.

5. **WeakGain** uses the invariant $K(Y-PM)\le1$ to exclude full releases for $0\le KP\le1$ when $D(q)<P$. This covers both settings. It yields no positive rate at zero gain.

## D3. What the offsets can and cannot explain

Three further modules in `CNNA.PaperEBarrier` analyze the original roll for the prepared rotating train.

- [ResidualBarrier](ResidualBarrier.lean) links Dot's `fraction` to Claude's `yield` by definitional equality. Write $R=Y-PM$. For $KP\ge1$, once $2KR\ge1$ it stays so with nonnegative increments. In the positive branch the lower bound follows from $2(z+(1-z)^2)=1+z^2+(1-z)^2$. The proof uses the actual `backlog_step`.
- [CaptureBarrier](CaptureBarrier.lean) shows that a residual strictly below this barrier must still equal the entire input. At the end of the first corrected block each dose is $P/2$. Therefore $1\le2KR$ and $R\le P$ hold at every subsequent snapshot for either arm, including the silent tail, in any sufficiently supplied run satisfying `Captures`.
- [OffsetWitness](OffsetWitness.lean) separates completed count $m$ and partial mass $b$ using the proof relation `Marking` on actual fresh projections. `split_mass` gives $M=m+b$. A label at each tick requires a proof of equality to one or strict inequality. Universal decidability of real equality is not used. `verified_preload` gives the existing local floor specification at dose $Y-Pb$ when $0\le R<P$. `captured_shift` covers the upper tie too. Given a previous offset $d\le b$ and $Y=Pd+lP+v$ with $l$ a native natural and $2Kv<1$, one must have $Pd+v\le Pb$. Otherwise $0<Pd+v-Pb\le v$ and subtracting this positive value would leave a different admissible remainder for the integer $lP$, contradicting uniqueness.

For a classified pair of tapes after startup set $W_i=Y_i/P$ and $S_i=b_i$. Then $m_i=\lceil W_i-S_i\rceil-1$ on the closed upper boundary. When $W_A+W_B=n$ and $-S_A-S_B=c+\gamma$ with $c$ integral, $0\le\gamma<1$, write $x=\{W_A-S_A\}$. The ceiling identity gives

$$
m_A+m_B=n+c-[x>\gamma]-[x=0]-[x=\gamma].
$$

For $x=\gamma=0$ both ties count. The shorter formula proposed in Review 4 requires both ties to be absent. A constant offset across a window requires no further positive partial releases. The [uniform recurrence proof](../numerics/Recurrence.md) does not assume this. The ceiling formula, classification of all finite tapes in ordinary real analysis, angular net and counting argument are manuscript results. The native offset theorem alone is conditional. [H11Uniform](../algorithm/H11Uniform.lean) supplies the markings on the quadratic field. [RobustGap](../sweep/RobustGap.lean) proves recurrence independently, even without them.
