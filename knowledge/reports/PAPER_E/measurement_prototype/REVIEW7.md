# Review 7 · What enforces a single record?

Unsealed working study. Based on [a343c236](https://github.com/antaris82/CNNA-Research/commit/a343c236b33d862afb3809c165884cb8b96c1cc3). The external reviews of the parent do not vet this revision. Jan Seeck edits Paper E. OpenAI (Sol 6.x, Astra 6.3, Dot) is credited for formalization and Anthropic (Claude Opus 5.5, Fable 5.2) for review. The five Dot sources in ancillary are from the supplied Review 6 package. Claude proposed the initial-credit comparison D4. OpenAI implemented the new results including the two-arm witness, control, contrast, initial tape, ray and grid arguments. No catalogue acceptance, release, queue claim or integration is implied.

## Read the claims in this order

| Question | Lean endpoint or other evidence | Boundary |
|---|---|---|
| Is the deficit inequality a consequence of conservation? | [deficit_iff](service/ServiceGuard.lean), [native_pair_witness](breach/BreachPair.lean) and [state proof](breach/PROOF.md) | False in H12. The second positive cell begins before the first completes. The same counterexample works for both transport settings. |
| Can the existing cell law restore the count? | [next_poll](service/ServiceProgram.lean), [pair_exact](service/ServicePair.lean), [map](service/PROOF.md) | Yes after local service, with H13. Holding the bank and charging the additional ready supply are explicit changes. No autonomous buffer is derived. |
| Can a single fixed effect already read that later difference? | [contrast](service/ServiceContrast.lean), [reached_contrast](service/ServiceEffect.lean) | The contrast squared is at most the initial projected weight. A common finite mixture obeys the same bound. |
| Can unknown old records rescue the event detector? | [drp_test](ancillary/PreloadedDRP.lean), [no_ray_homogeneity](ancillary/PreloadedRay.lean), [scope](ancillary/PROOF.md) | No for the tested weak-source class with a previously dark bank and fresh Ready supply. The second native test includes overload. |
| Is the obstruction visible without overload? | [Seven-row rational certificate](numerics/ray_check.py), manuscript §10.2–10.3 | Yes for the indicated event criterion. Paper argument with exact external bounds. No Lean theorem about an invariant measure or weak convergence. |
| Can identical marginal data have different joint events? | [comparison](ensemble/GridComparison.lean), [derivation](ensemble/PROOF.md) | Yes for H6. Credits are supplied once per run. Counts pooled over a grid and a time window give joint limits 0 or 1/8. This does not select a physical distribution. |

## DRP and a repeatable falsification test

The [paper, §4.3–4.4](https://doi.org/10.3390/e28111265) defines a criterion for stationary inputs and distinguishes the resolved-event and current regimes. In [post 17](https://www.astronews.com/community/threads/a-qft-based-quantum-universe-without-many-worlds.12619/post-157188) the two numbered tasks correspond to MI1 and MI2. The open hypotheses concern effective randomness, nonlinear detector degrees of freedom and the construction of solvable models. The post does not assign a multi-arm law to this experiment.

1. Fix the instrument, gain, block duration and a full-release criterion. Count new events only. Give a source identification and specify all outcomes before comparing intensities. Weak H11 has strictly positive incident capacity and zero event count. If these channels are exhaustive, normalization and every fixed positive efficiency fail. The zero map is itself homogeneous.
2. On the signal modes only, take one uniform initial orientation evolved by the port rotation. This yields stationarity under block shifts. The coherence is $(T/2)I_2$. This calibration hypothesis excludes the apparatus marker and does not identify a full optical density operator. Use the same normalized gain $3/2$ at $T=1/4$ and $1$. For the latter, before any positive excess, $r=W-M_0$. After $n/2-2/\sqrt7\ge M_0+1/2$ the residual is in $[1/2,1]$ forever. For positive excess the new minimum is $5/9$. Zero-dose ticks preserve this interval.
3. At a candidate late bright contact set $t=\tan(p/2)$ and $p=-2\theta_k$ or $\pi-2\theta_k$. In the interval from $-901/10000$ to $-899/10000$ bound all seven weights using $(u_j+i\sqrt7 v_j)/d_j=((1+3i\sqrt7)/8)^j$. The numerator of $\cos(p-2j\varphi)$ is $u_j(1-t^2)+2v_j\sqrt7 t$ over $d_j(1+t^2)$. The code bounds each term separately and uses all denominator endpoints. It propagates the residual with endpoint and critical-point checks at $0,4/9,2/3$. Its last control is at least $689371089036633/674000000000000>1.01$. The target arc has positive angular measure. Its visit frequency is at least $6.31\cdot10^{-5}$ per block in each arm. This is a lower bound, not a computed limiting rate.
4. Either a positive bright rate exists or it fails to converge. Neither alternative gives a homogeneous full-release law together with the dim case. The manuscript also constructs a reduced stationary joining on paper. Event indicators are evaluated in the invariant law, without passing a discontinuous function through weak convergence. This comparison does not imply a counterexample to the conditional Detector Response Theorem. It tests the use of an event definition and a source assignment on a specified domain.

## Independent reproduction

Use the [checkout instructions](README.md#reproduce-from-a-checkout) with an empty logs directory. The [author checks](evidence/README.md) identify scope and provenance. Run the four small controls from this directory without Python optimization.

~~~sh
python3 -B numerics/hold_check.py
python3 -B numerics/ray_check.py
python3 -B ancillary/preloaded_check.py
python3 -B ensemble/grid_check.py
~~~

Compare [holding](evidence/hold_check_7.log), [ray](evidence/ray_check_7.log), [old records](evidence/preloaded_check_7.log) and [grids](evidence/grid_check_7.log). The hold script uses two independent precision settings, not two independent algorithms. For four blocks it gives the A deficit about 0.60260034 against headroom 0.15502449. Two held ticks after the early contact prevent the second A start. Each extra ready cell costs squared norm two. The stationary proof, clock time, source interpretation and the missing buffer deserve separate review.
