# Which long-lag predictions survive an imperfect measurement?

[Paper, §§7–9](../CNNA_Two_Channel_Measurement_Prototype.pdf) · [Trial protocol](../heralds/README.md) · [Program](sensitivity.py) · [Expected output](sensitivity.log)

The two deep minima concern **ordered blocks** of the rotating H6 preparation. Their existence does not follow from the use of a balanced splitter. No laboratory event file was available here. The following sensitivity calculations use separate error models. A zero or a bound for one need not survive the others. Except for results cited from the paper, these are derivations and executable checks outside Lean.

## 1. Missing and extra heralds

Let $G(m)=4C_m$ use the true block distance $m$, with B first. Assume every actual block updates the counters. Keep its herald independently with probability $h$. Between two retained heralds separated by $l$ observed steps the true distance has distribution

$$
P_l(m)=\binom{m-1}{l-1}h^l(1-h)^{m-l},\qquad m\ge l.
$$

There are $l-1$ retained heralds between the endpoints and the last one is retained. The limiting ratio of expected pair and marginal frequencies is $\sum_m P_l(m)G(m)$. For example, take all eligible retained anchors in a long interval of true indices. For each fixed $m$ the expected contribution per true index tends to $hP_l(m)C_m$. End effects vanish by truncating the summable tail, and the two marginal frequencies conditional on an anchor still tend to $1/2$. This calculation concerns expected frequencies, not the expectation of a random finite ratio.

For **extra** heralds instead, assume each observed slot independently contains a genuine update with probability $h$. Other slots give no mark or update. Conditional on genuine endpoints the distance is $1+\mathrm{Binomial}(l-1,h)$. The factor $h^2$ cancels against the product of the margins. The same mixture argument follows by anchoring at true updates and counting how many extra slots separate them.

| Retention $h$ | H6, missing, 100 | Independent rotating, missing, 100 | H6, missing, 752 | Independent rotating, missing, 752 | H6, extra, 752 |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.029406 | 0.500282 | 0.001592 | 0.500000 | 0.001592 |
| 0.99999 | 0.030310 | 0.500736 | 0.008554 | 0.503298 | 0.008545 |
| 0.9999 | 0.038449 | 0.504825 | 0.071064 | 0.533191 | 0.070962 |
| 0.999 | 0.119674 | 0.545970 | 0.618122 | 0.810225 | 0.617240 |
| 0.99 | 0.776840 | 0.893213 | 1.002438 | 0.999759 | 1.002327 |
| 0.56 | 0.999837 | 1.000000 | 1.000000 | 1.000000 | 0.999972 |

Here $h$ in the last column is the genuine fraction. The program integrates the parity arcs of Theorem 8 at each lag, including odd lags. For the independent control, replace $G(m)$ by $1-\cos(2m\varphi)/2$. The program cross-checks both mixtures against their probability generating functions.

[Guerreiro et al., p. 2 and Fig. 2](https://arxiv.org/pdf/1204.1712) report roughly 56% efficiency at the herald detector and coupling of order 35%. Neither determines $h$ among model updates. The $0.56$ row illustrates a regime where every incident herald photon corresponds to an update and detector inefficiency alone loses the index. If only accepted triggers advance the source and both counters, this loss mechanism is absent. A permanent block index also allows pairing by true separation, without compressing gaps. This requires a record of the preparation and actual updates independent of the output clicks.

## 2. Output losses, accidental counts and sample size

Independent output losses with constant positive retention preserve $G$ but reduce the number of observable pairs. Now let each gated bit be the logical OR of a retained mark and an independent accidental with probability $\nu_i$, independent across arms and trials. For total marginal probabilities $p_i$,

$$
G_{\rm obs}=1+(G-1)(1-\nu_A/p_A)(1-\nu_B/p_B).
$$

Indeed the covariance scales by the product of the two signal retention probabilities and $(1-\nu_A)(1-\nu_B)$. Dividing by $p_Ap_B$ gives the formula.

For scale, use the spacelike values $p_A=0.01703$, $p_B=0.01090$, $N=17{,}145{,}000$ from [Table I](https://arxiv.org/pdf/1204.1712) as comparable across runs. Take $\nu_A=\nu_B=9\times10^{-6}$ from the displaced-bin estimate **as an assumption**. Using $(N-l)p_Ap_BG_{\rm obs}$ to project counts gives

| Lag | H6 without accidentals | H6 with accidentals | H6 projected pairs with accidentals | Independent rotating projected pairs with accidentals |
|---:|---:|---:|---:|---:|
| 100 | 0.029406 | 0.030720 | 97.8 | 1,594.3 |
| 752 | 0.001592 | 0.002944 | 9.4 | 1,593.4 |

This uses asymptotic ratios and assumes comparable efficiencies for a **different preparation**. The projections are neither counts from that paper nor confidence intervals. The displaced bin is not a measurement of both arms' independent in-gate backgrounds. Dead time, afterpulsing, multipair emission, drift or state updates caused by a lost signal can violate the assumptions. The two detector efficiencies near 10% should not be applied again to the reported marginals.

## 3. Angle errors before the counters

For a fixed step $\theta=\varphi+\Delta$, set $a_k=\cos^2(\pi/4+k\theta)$ and $b_k=1-a_k$, with unit thresholds and empty balances. Summation gives

$$
W_A(n)=n/2+[\cos((2n-1)\theta)-\cos\theta]/(4\sin\theta).
$$

For the small offsets tabulated, the correction is in $(-1,1/2)$. The two arcs have radii $\theta$ and $\arccos(2\sin\theta-\cos\theta)$, by the zero and $-1/2$ crossings. Adjacent unlike arcs remain disjoint. Assuming $\theta/\pi$ irrational, each boundary affects at most finitely many indices and the parity integration still applies. These are perturbations of the prepared weights, with no change to the stipulated H6 rule.

| Step error in radians | H6 at 100 | H6 at 752 | Independent rotating at 752 |
|---:|---:|---:|---:|
| $-10^{-4}$ | 0.016697 | 0.102998 | 0.505551 |
| $-10^{-6}$ | 0.029279 | 0.000323 | 0.500000 |
| 0 | 0.029406 | 0.001592 | 0.500000 |
| $10^{-6}$ | 0.029533 | 0.003507 | 0.500002 |
| $10^{-4}$ | 0.042115 | 0.104544 | 0.505738 |
| $10^{-3}$ | 0.156500 | 0.958272 | 0.967251 |

**Finite deterministic guarantee.** For $1\le n\le6000$, let $d_n$ be the distance of the unperturbed $W_A(n)$ to an integer. It is the same in B. If each normalized dose changes by at most $e$, the cumulative error is at most $ne$. For a fixed step error, the derivative of the displayed correction has magnitude at most $n+2$ throughout $|\Delta|\le0.001$, since $\sin\theta>1/2$. Thus either $e<\min d_n/n$ or, separately, $|\Delta|<\min d_n/(n+2)$ suffices for unchanged block marks. The program encloses the ideal cumulative weights in integer arithmetic. Conservative sufficient radii are $2.20\times10^{-9}$ per dose and $2.19\times10^{-9}$ radians per step, respectively. These protect the entire 6,000-block H6 output, a stronger requirement than similar average counts. They do not certify the perturbed receiver's intermediate contacts, waiting times or release margins.

## 4. Independent angle jitter

A different error model perturbs each prepared angle separately, $a_k=\cos^2(\pi/4+k\varphi+\epsilon_k)$ with independent centered Gaussian $\epsilon_k$ of standard deviation $\sigma>0$ in radians. Keep $b_k=1-a_k$. This is not a random walk in the angle. At positive even lag $l$, with $u=\exp(-4\sigma^2)$, the limiting ratio of expected frequencies satisfies

$$
G_{\rm H6}(l)\le\sqrt{2\big[u\sin^2(l\varphi)/\sin^2\varphi+l(1-u)\big]}.
$$

**Proof.** Write $x=\{W_A(k)\}$. Its distribution tends to uniform on the circle. For each nonzero integer frequency $j$ the modulus of $\mathbb E\exp(2\pi i j a_k)$ is uniformly less than one by continuity in the base phase, compactness and the continuous nondegenerate dose distribution. Independence makes each nonconstant Fourier coefficient of the accumulated balance tend to zero. Trigonometric approximation gives weak convergence. The distribution functions converge uniformly since the limit is continuous, so one may replace $x$ by a uniform balance in intersections of a bounded number of arcs, uniformly over future doses. The future doses are independent of $x$. Phase averages then converge by irrational rotation, as the expected arc length depends continuously on phase.

Let $S=\sum_{j=0}^{l-1}a_{k+j}$ and $m=S-l/2$. B at $k$ means $x<1-a_k$ almost surely. A at $k+l$ requires $\{x+m\}\ge1-a_{k+l}$. The allowed length is at most

$$
(-m)_+ + (m+a_{k+l}-a_k)_+ .
$$

Indeed $x+m<0$ costs at most the first term. Otherwise $x\ge1-m-a_{k+l}$, giving the second. Averaging over phase and future errors gives at most $\mathbb E|m|$ because the second argument is the next shifted sum. Both marginal means are $1/2$ by the bounded balance and phase averaging. Finally the phase mean of the squared conditional mean of $m$ is $u\sin^2(l\varphi)/(8\sin^2\varphi)$ by summing the sinusoid. The mean conditional variance is $l(1-u)/8$ by independence and the Gaussian characteristic function. Apply $4\mathbb E|m|\le4\sqrt{\mathbb E m^2}$.

At $\sigma=0.001$ the upper bounds are 0.04571 and 0.07758. Independent single excitations with the same jitter give $1-u\cos(2l\varphi)/2$, about 0.50028 and 0.50000. The bound protects a contrast under these assumptions. It does not preserve the exact minima. The proof takes the long-time limit **before** decreasing the jitter, gives no mixing time and does not apply at $\sigma=0$.

## 5. Timing and gate selection on the H12 run

In the [finite H12 schedule](../evidence/completions_9.csv), subtract the arm flight offsets. Write $E_k$ for the planned end of block $k$, including the preset pauses, and $t_k$ for the first full release in that block. The program reproduces all 5,999 active labels from the ideal cumulative weights and checks each completion. For this train $t_k$ is $E_k-1$ or $E_k$ depending on the contact. This relation need not hold for arbitrary longer pauses.

| Block lag | Completion difference, all anchors | B to A only | Pairs before gating | Pairs with one-tick gate at start + 5 |
|---:|---:|---:|---:|---:|
| 100 | 554–567 | 555–563 | 42 | 12 |
| 752 | 4,204–4,213 | 4,209–4,212 | 3 | 0 |

All times in this table are **ticks**. For the final column suppose a herald marks the start of each block, with no jitter. A common fixed delay followed by a one-tick gate selects certain phases. Such selection need not cancel in the ratio. The accepted pairs at lag 100 give 0.03947 versus 0.02848 before gating. There is no identification of these model start times with measured herald times.

A remedy for a controlled schedule is to center gates at $E_k-1/2$ using the plan recorded **before** the trial. With a fixed reference clock and residual time error bounded by $\rho<3/2$, half-width $1/2+\rho$ includes both classes. Adjacent centers differ by at least four ticks, so the gates are disjoint. A one-tick gate alone guarantees coverage only at zero error, with both boundaries included. With continuous symmetric timing error it accepts either class with the same probability. A signal entering a different gate then needs an absolute error of at least three ticks.

Only for scale, take one tick as 1 ns. [Guerreiro et al., p. 2](https://arxiv.org/pdf/1204.1712) give jitters of 400 ps for the outputs and 1.2 ns for the herald, TDC resolution 50 ps and a 1 ns coincidence window. Interpreting the jitter figures as independent Gaussian standard deviations or as Gaussian full widths at half maximum gives combined standard deviations of 1.265 or 0.537 ns. A centered 1 ns gate on a single peak then retains approximately 0.307 or 0.648. At the two equally displaced classes above, the retentions would be 0.285 or 0.469. The probabilities of a residual of magnitude at least 3 ns are 0.0177 or $2.34\times10^{-8}$, respectively. These are tail scenarios, not measured misassignment rates. The program also varies the half-width by 50 ps as a sensitivity check. The paper does not establish a Gaussian response law or identify the model tick. Its 17,145,000 heralds in 30 minutes imply a mean interval near 105 microseconds, compared with an average of 5.595 ns per block in the fast schedule (33,568 ticks for 6,000 blocks). A time conversion alone cannot identify the two trains.

## Reproduction and limits

Run from this directory with assertions enabled.

~~~sh
python3 -B sensitivity.py
~~~

Compare with [sensitivity.log](sensitivity.log). The finite floor bounds and labels use integer enclosures. If $e^{2in\varphi}=(u_n+i\sqrt7 v_n)/8^n$, the exact correction to $n/2$ is $(3u_n+7v_n-3\cdot8^n)\sqrt7/(28\cdot8^n)$. All other sensitivity tables use ordinary floating-point evaluations. The probability sums start at their modes. The decreasing upper tail is truncated when a geometric bound on the omitted unnormalized weight falls below $10^{-16}$ relative to the mode. These controls are reproducible calculations, not confidence guarantees or new Lean certificates.

## Pairing with gaps in a real index

[Original-index analyzer](indexed.py) · [Simulated example](../heralds/synthetic.csv) · [Expected output](indexed.log)

~~~sh
python3 -B indexed.py ../heralds/synthetic.csv
~~~

Use a CSV with columns **run,trial,A,B**. Here **trial** is the original integer update index. Each group consists of strictly increasing indices. Preserve 00 and 11. An absent row means unknown outcomes. Pair two available endpoints only if their indices differ by exactly the requested lag within the same run. Compute both margins on those same eligible pairs. The printed ratio is an exact fraction or undefined if a marginal vanishes. Pool comparable runs only. A sequence number assigned after loss cannot reconstruct missing indices.

For independent herald retention with constant probability $h>0$, any particular pair survives with probability $h^2$. The same factor occurs in each expected eligible count, so it cancels from the ratio of those expectations. Phase-dependent loss or selection on the outcome can invalidate this conclusion. A fixed record with holes need not reproduce the full ratio. Compare with [consecutive heralds](../heralds/ordered_heralds.py) only if the physical meaning of each index is specified.
