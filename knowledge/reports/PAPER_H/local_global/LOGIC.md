# Finite readout, common preparation and strong convergence

[RegionalLogicDraft.lean](RegionalLogicDraft.lean) extends the question in Paper H, § Logic at the clock limit, to a fixed native autonomous detector. All draft names below carry the prefix `LocalStar.Rootless.RegionalLogic.` The direct imports are `Phase3_0154.SharedRecordFiniteHistory` and `TreeAnalysis.SupremumScope`.

## What is held fixed

Fix a spine pin $o=\mathrm{spine}(z)$, the completed real carrier $H=$ `LocalStar.Rootless.OmegaHaarNamedEnergyCompletion o`, its energy pairing $B$ and one step $T=$ `LocalStar.Rootless.ffAutoDual z`. Write $M_{a,k}$ for `ffAutoDualMark z a k` and $Q_{b,j}$ for `ffAutoDualPrecursor z b j` in `LocalStar.Rootless`. Both channels $a,b$ are Boolean. The age $k$ indexes this particular mark family. Define

$$s_{a,i}(x)=B(M_{a,0},T^{i+1}x).$$

`sample_pulse` uses `LocalStar.Rootless.ff_hist_sample_adjoint` and `LocalStar.Rootless.ff_aut_dual_precursor_gram` to prove $s_{a,i}(Q_{b,j+1})=\delta_{ab}\delta_{ij}$. `delay_all_ages` uses `LocalStar.Rootless.ff_aut_dual_delay_silent`.

**A direct test of reduced autonomy.** For any $N$, `equal_energy_divergence` exhibits two unit preparations $Q_{\mathrm{true},N+1}$ and $Q_{\mathrm{false},N+1}$. On both, every $M_{a,k}$ reads zero at every step $0,\ldots,N$. The true channel at age zero then reads one on the first input and zero on the second at step $N+1$. Thus even the complete past of this mark family through a finite horizon, together with the energy, cannot determine that next sample for all inputs. This is compatible with a deterministic global $T$. A richer observation could distinguish the inputs. This result gives no stochastic law, apparatus state selection or physical duration per step.

## A compatible family and its exact logical cost

Let $p$ be any Boolean stream on native `TreeN`. For horizon $n$ use the first true index $j\le n$ if present. `prepare` sets $X_n=Q_{b,j+1}$ in that case and $X_n=0$ otherwise. This finite search is `TreeQ.findFirst` followed by the Boolean check. The stream is an input to a test family. The construction does not derive $p$ from the dynamics.

* `initial_dark`, `finite_energy`, `bounded_energy` and `finite_test` show initial silence on all marks, a nondecreasing energy in $\{0,1\}$, and the finite dichotomy of a witnessed pulse or silence through the chosen horizon.
* `compatible` proves $s_{a,i}(X_n)=s_{a,i}(X_m)$ whenever $i\le n\le m$ for both channels. `persistent` proves $X_n=X_m$ after a hit. Prior silence does not imply equality of these vectors.
* `CommonReadout` requires one $x\in H$ with $s_{a,i}(x)=s_{a,i}(X_i)$ for all $a,i$. `Quiet` means every diagonal sample of channel $b$ vanishes. `Hit` requires a unit diagonal sample with an index. `quiet_iff` and `hit_iff` identify these propositions with all-false and existence of a true bit.

The strengths are universal over $p$ at each fixed pin and channel. These are propositional equivalences in Lean.

| Demand | Exact strength | Draft theorem |
|---|---|---|
| Silence or its negation | `TreeR.WLPO` | `decide_iff_wlpo` |
| A hit follows from negated silence | `TreeR.MarkovPrinciple` | `witness_iff_markov` |
| A hit or silence | `TreeR.LPO` | `resolve_iff_lpo` |
| Strong convergence of the preparations | `TreeR.LPO` | `strong_iff_lpo` |
| A common readout satisfying the comparison below | `TreeR.LPO` | `tight_realization_iff_strong` with `strong_iff_lpo` |

For one stream, `strong_iff_split` proves that strong convergence is equivalent to the corresponding hit-or-all-false disjunction. One direction is eventual constancy. For the other, apply `LocalStar.Rootless.p3g_strong_energy_converges` with a tolerance strictly below one. Inspect the horizon provided by convergence. If it is still silent, any later hit would force a unit-energy limit by persistence and `LocalStar.Rootless.omegaHaarCompletion_limit_unique`, contradicting the energy estimate at the silent horizon. `limit_realizes` proves that the limit realizes both channels. The comparison uses `LocalStar.Rootless.OmegaHaarCompletionConverges` and `LocalStar.Rootless.r73_haarConverges_iff_sqDist`.

## How much control of unseen signals suffices?

`TightReadout` requires some $y\in H$ and $N$ with

$$s_{b,i}(y)=0\quad(i>N),\qquad B(x-y,x-y)<1.$$

Only this one tolerance and channel are requested. An exact unit sample on $x$ beyond $N$ would cost at least one unit of residual energy. `unit_cost` derives this from `LocalStar.Rootless.ff_hist_minimum_energy` on a singleton. `split_of_tight` then reduces the whole question to a finite prefix. In the converse direction an eventually constant preparation supplies its own comparison vector. The strict threshold matters to this argument. A later unit pulse and the zero comparison have squared distance exactly one.

The equivalence concerns existence of a common realization **with that extra estimate**. No implication from unrestricted common realization to LPO is claimed. This estimate concerns detector time and differs from spatial energy tightness in G746. Prefix extension here increases the observation horizon on one completed carrier. It does not enlarge arity or construct a continuum time. The inputs already use completed vectors, even though each displayed pulse test reduces to finitely many Boolean values. Neither a change in logic nor a growing observation horizon constitutes a semiclassical limit.

## Verification

Lean 4.35.0 accepted this standalone draft with native dependencies. A separate `#print axioms` pass for all 26 theorems and eight definitions reported only `propext` and `Quot.sound` throughout. No axiom of choice, Markov principle, WLPO or LPO was added. The equivalences do not supply a general algorithm for deciding infinite silence.
