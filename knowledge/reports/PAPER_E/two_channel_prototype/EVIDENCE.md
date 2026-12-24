# A two-channel measurement prototype — Evidence by claim

**PE-20261224-R2 · 24 December 2026.** The proof status of each numbered result appears on page 40. Here is the crosswalk to the detailed rows below. The apparatus labels H1 through H19 refer to different assumptions and sometimes different instruments.

| Current paper | Historical log or separate study | Proof boundary |
|---|---|---|
| 2.1, 3.1, A.1, A.2 | §§1–7 | Calibrated rotation and ledger, rigidity and lag limits. The arbitrary complementary-dose statement and the one-sided return exposition are paper arguments. |
| 4.1, C.1, C.2 | §§8.6–8.12 | Finite matching and recurrent gaps. The numerical examples have their own checks. |
| 4.2, E.1–E.3 | §§9.8–9.22 | Matched bank, pilot, live coupled installation and finite supply. The proof does not give a universal gain. |
| §§4.3, E.4 and E.5 | §§9.13–9.22 | Transfer and tag reconstruction precede the relative echo test in E.5. Physical calibration would need an independent echo. |
| 5, F.1 and F.2 | §§9.23–9.34 | Separate unitary realizations, history, contrast and ready cost. Effect reformulation in the paper. |
| 6.1 | §§9.1–9.4 and log Appendix A | Alternation in the fixed setup, followed by the paper deletion argument on original update indices. |
| 7.1 | §§10–10.2 | Seven-step interval argument and finite rational checks. |
| D.1, D.2 | §§8.13–8.20 | The general positive-density argument is on paper. Finite service has Lean witnesses. |
| D.3 | §8.20 and [seven new modules](native/README.md) | New polynomial window, frequency and deadline reductions, and late crossing transfer. Read the residual assumptions in the proof map. |
| G.1 and G.2 | Separate reservoir studies CL-311–313 | Occupied inlet decay and independent preload debit. The step is specified. Work output and a spontaneous switch law are not derived. |

## Editions and review status

The review log e43c4db4 is a historical branch snapshot. The acdaca40 studies are ancestors of main at 85303bf5. CL-311 through CL-323 were open there. Two further obligations are proposed for D.3, CL-324 on the limiting frequencies and CL-325 on the common schedule. No catalogue acceptance, production integration or external peer review is asserted.

The remaining tables label rows by the **historical research log**, except for explicit current-paper entries and separate study IDs.

## Reading the sources

Paths use the following roots. A hash sign introduces the exact local declaration name to search for in that file. Lean references identify statements relevant to the row. The prose sometimes proves a real-variable version by a different argument. A script checks finite cases. **Analysis** marks conclusions for which this guide relies on a paper proof, a calculation or an observation model.

| Key | Source |
|---|---|
| R | [Review-e43c4db4.zip](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/archive/Review-e43c4db4.zip) → `knowledge/reports/PAPER_E/measurement_prototype/`. [Log and study](https://github.com/antaris82/CNNA-Research/tree/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype) |
| P | [Earlier prototype](https://github.com/antaris82/CNNA-Research/tree/e6d305002d94a83ffc8160b5973891c2a087a6b7/knowledge/reports/PAPER_E/register_complexity/temporal/limits/prototype). Selected earlier sources are included in [Predecessors.zip](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/archive/Predecessors.zip). The archive records paths and SHA-256 values in `R/evidence/studies.tsv` and `R/evidence/rigidity.tsv`. Follow `R/links/Study-01.md` and `R/links/Calibration-01.md`. |
| O, C | [Studies-acdaca40.zip](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/archive/Studies-acdaca40.zip) → `knowledge/reports/PAPER_E/`, then [omega_reservoir](https://github.com/antaris82/CNNA-Research/tree/acdaca406e29d364f2032593118a9eb1d71076fd/knowledge/reports/PAPER_E/omega_reservoir) for O or [omega_comparison](https://github.com/antaris82/CNNA-Research/tree/acdaca406e29d364f2032593118a9eb1d71076fd/knowledge/reports/PAPER_E/omega_comparison) for C. These are separate studies. |

## From a prepared pair to a station record

| Log | Result and boundary | Evidence |
|---|---|---|
| §§1–2 | H1–H5. Initial calibration, conserved port mass, silent unexcited marker, complementary deposits. Calibration is supplied. | `P/Preload.lean#launch_limit`, `P/Trajectory.lean#port_mass`, `P/SyncRegister.lean#unmarked_source`, `P/NullPair.lean#deposits` |
| §3 | Three readings on one arm recover the scale. Two need not suffice. The cumulative correction is bounded. | `P/local/SingleArm.lean#calibrated`, `P/local/MinimalArm.lean#two_insufficient`, `P/Band.lean#potential_bound`, `P/Band.lean#potential_change` |
| §§4–5 | H6. Maximal withdrawal, empty initial accounts, ideal ray. Exclusivity after startup, stability on each finite horizon and rigidity under eventual unit total increments. | `P/IntrinsicCounter.lean#step_forced`, `P/Latency.lean#exclusive`, `P/ContactLimit.lean#all_contacts_stable`, `P/local/Rigidity.lean#threshold_rigidity`, `P/local/Thinning.lean#two_three` |
| §§6, 8.1 | Early versus late withdrawal, restart obstruction and serial alternative. | `P/local/ContactDynamics.lean#ideal_alternatives`, `P/local/RestartTest.lean#no_future_decoder`, `R/serial/SerialLocal.lean#local_word`, `R/serial/SerialStatic.lean#static_word` |
| §7 | H6 lags 0, 1, 2 and finite approximation. The horizon is chosen before the precision of the preparation. | `R/formal/LagLimits.lean#theorem_eight`, `R/formal/LagLimits.lean#finite_realization`, `R/formal/LagFrame.lean#recorded_in_every_frame`, `R/check_lags.py` |
| §§7.2, 8.1–8.5 | H7–H9. Transport, calibration, path ambiguity and corrected pairs. A chart assigns positions. A record age alone gives no range. | `R/train/TrainLag.lean#bridge`, `R/front/FrontDistance.lean#first_iff`, `R/space/Ambiguity.lean#three_charts`, `R/space/UniformSign.lean#uniform_iff`, `R/lorentz/ScreenLag.lean#correlation`, `R/space/check_routes.py` |

## Which apparatus realizes which count?

| Log | Claim | Evidence |
|---|---|---|
| §§8.6–8.8 | H10–H11. Finite stock, gain selected for the horizon. The single-cell test is separate. | `R/trigger/BenchProtocol.lean#finite_prototype`, `R/trigger/Clicks.lean#two_settings`, `R/readthrough/NoExactTrace.lean#no_exact_trace`, `R/window/WindowWitness.lean#lamp_witness` |
| §§8.9–8.12 | Fixed gain can track mass and still miss full records. **Analysis** for the numerical onset and shorter recurrence bounds. | `R/fixed/ArmRate.lean#arm_rate`, `R/fixed/WeakGain.lean#weak_settings`, `R/sweep/RobustGap.lean#robust_gap`, `R/numerics/Recurrence.md`, `R/numerics/net_independent.py`, `R/numerics/band.py` |
| §§8.13–8.15 | H12. Renewal completes positive seeds above unit renewal gain but may overcount. **Analysis** for the general surplus estimate. | `R/regrowth/RegrowthEnd.lean#unit_cube`, `R/completion/H12Latency.lean#completed`, `R/breach/BreachPair.lean#native_pair_witness`, `R/numerics/settled.py` |
| §§8.16–8.20 | H13 feedback and H12 with prepared pauses. The schedules consume different numbers of ticks. | `R/service/ServicePair.lean#pair_exact`, `R/dot8/DotServiceBudget.lean#pair_capacity_obstruction`, `R/pad8/PadVariableRun.lean#variable_one_run`, `R/fast9/FastOptimal.lean#fast_optimal`, `R/numerics/pause_recheck.py` |
| §8.20 | Historical controls only. See the [D.3 proof map](native/README.md) for the new native results and remaining analysis. | `R/numerics/hold_check.py`, `R/numerics/timing_table.py` |
| §§9.8–9.12 | H14–H15. Matched supply, finite pilot gain criterion and eventual failure. Reconstructing a row still requires a receiver preparation. | `R/source12/Rot12Match.lean#steady_iff`, `R/source12/Pilot12Gain.lean#gain_iff`, `R/source12/Pilot12Limit.lean#missed_after`, `R/source12/Herald12Pairs.lean#heralded`, `R/source12/check_pilot.py` |
| §§9.13–9.17 | H16. Rotation, divided clock, record inversion and common scale freedom. | `R/link13/Rot13Synthesis.lean#source_lift`, `R/link13/Link13Record.lean#trace_to_source`, `R/link13/Link13Experiment.lean#joint_experiment`, `R/link13/Action13Scale.lean#freedom`, `R/link13/check_link.py` |
| §§9.18–9.22 | H17. Live transfer, local debit, sufficient service and direct operation. Numerical schedules use specified stocks and gains. | `R/live14/Live14Omega.lean#balanced_run`, `R/live14/Pulse14Sharp.lean#debit_iff_gain`, `R/live14/Live14Direct.lean#no_divider`, `R/live14/Det14Clock.lean#live_pair_iff`, `R/live14/check_live.py` |

## Control, interference and the meaning of gain

| Log | Test | Evidence |
|---|---|---|
| §§9.23–9.25 | Reversible splitter on the initialized run. Two distinct obstructions for a common auxiliary input at the pilot and receiver. | `R/unit15/Unit15TPatch.lean#orbit`, `R/unit15/Unit15SBound.lean#combined_minimum`, `R/unit15/Unit15DSwitch.lean#uniform_now`, `R/unit15/Unit15Sharp.lean#sharp` |
| §§9.26–9.28, A | H18. Prepared matched controls and exact darkness. The signed port test holds the preload fixed during silence. | `R/unit15/Unit15Network.lean#unitary`, `R/unit15/Unit15Observable.lean#cubic`, `R/unit15/Unit15Resource.lean#two_necessary`, `R/unit15/Unit15Fuel.lean#actual_debit`, `R/check_appendix.py` |
| §§9.29–9.32 | H19. Joint coherent access, depleted field, moving record, contrast, redundant markers and additive debit. No independent work source in the marker account. | `R/unit16/Unit16AOnline.lean#online_closed`, `R/unit16/Unit16Trail.lean#at_age`, `R/unit16/Unit16Balance.lean#determinant`, `R/unit16/Unit16Fringe.lean#erase`, `R/unit16/Unit16FMarginal.lean#joint`, `R/unit16/Unit16Installation.lean#total_budget` |
| §§9.33–9.34 | Cubic comparison, then removal of the signal. Common normalized ancillary vector and common evolution. **Analysis** uses binary fidelity to rederive the sharp target bound. | `R/unit16/Unit16Triple.lean#shortfall`, `R/unit16/Unit16Ages.lean#distinguish`, `R/unit16/Unit16LCubic.lean#sharp`, `R/unit16/Unit16Removed.lean#lost_control`, `R/unit16/check_backaction.py` |

## Observations and response

| Log | Test | Evidence |
|---|---|---|
| §§9.1–9.4, A | Fixed equal split. Preserve original update indices. **Analysis** for the acquisition model, marginal ratios, hypothetical loss, planning variance and drift counterexample. No ordered laboratory sample is included. | `R/static/StaticControl.lean#static_control`, `R/static/StaticPreload.lean#preload_classification`, `R/heralds/ordered_heralds.py`, `R/heralds/test_ordered_heralds.py`, `R/check_appendix.py` |
| §§9.5–9.7 | Rotating lags 100 and 752, certified limits, timed pairs and sparse changes. **Analysis** for transfer through the chosen noise models. H19 supplies no trials. | `R/lag11/Long11Result.lean#exact_limits`, `R/lag11/Long11Result.lean#sparse_limits`, `R/cert11/Cert11Values.lean#value752`, `R/clock11/Clock11Pair.lean#pair_iff`, `R/noise11/sensitivity.py` |
| §§10–10.2 | Detector response at fixed settings, mixtures, preloaded runs. **Analysis** for the seven-step rate test. | `R/ancillary/PreloadedDRP.lean#drp_test`, `R/ancillary/DotSameInstrumentMix.lean#mixture_two_counts`, `R/ancillary/PreloadedRay.lean#no_ray_homogeneity`, `R/numerics/ray_independent.py` |
| §§10.3–10.5 | Credit ensembles, changed output basis and grouped channels. **Analysis** for stationary measures and the three-channel density argument. | `R/ensemble/GridLimit.lean#joint_limit`, `R/dot8/DotDelayedChoice.lean#closed_formula`, `R/many8/ChannelLedger.lean#one_iff`, `R/many8/ChannelLimits.lean#balanced_failure` |
| §§1, 11 | **Analysis** for the comparison with Neumaier and Stör and the physical meaning of a click. MI1 and MI2 remain open. | `R/OBLIGATIONS.md` and the cited primary papers. |

## The independent reservoir study

Of the following comparisons, the log (§9.28 and appendix A) discusses the preloads and briefly mentions a separate contact. The new paper’s general linear memory identity and infinite geometric example are **analysis** by block elimination. For the specific return see `O/FullReturn.lean#inlet`. The remaining results extend the questions in §§9.32–9.34 and 11. The full incoming state is fixed when a cutoff is moved. Arbitrarily deep components may reach the chosen port. The charged mode, reference, coupled plane and state-dependent rotation are specified separately from H19.

| Study | Question or restriction | Evidence |
|---|---|---|
| CL-311–312 | Integer-labelled branching and height. Pumped binary port with initial charge 7/16 versus 9/16 in H18. Linear return with an occupied exterior and recovery of a previously hidden phase term. | `O/SignedBranches.lean#all_children`, `O/SignedBranches.lean#all_heights`, `O/PortDischarge.lean#binary`, `O/PortAfterglow.lean#cumulative_limit`, `O/FullReturn.lean#full_decay`, `O/TailCoherence.lean#recovered_cross_term` |
| CL-313 | State-controlled radiating contact, moving outlet, matched pulse, uniform perturbation estimate. Norm conservation coexists with loss of cross-run pairing. | `O/LiveLedger.lean#all_inputs`, `O/LiveDischarge.lean#emitted_limit`, `O/LiveDischarge.lean#autonomous_release`, `O/Nachtrag/LiveStability.lean#relative_stability`, `C/CapacityComparison.lean#compared_bounds` |
| CL-314–315 | A resting meter can turn under a weak train. One fixed inlet with finite first moment suffices for failure of uniform truncation. A second-moment bound suffices for stability. | `O/Review17/Res17Separation.lean#separation`, `O/SparseWorld.lean#fixed_finite_moment`, `O/UniformMeter.lean#uniform_stability` |
| CL-316–319 | Three signed inputs, second-pulse contrast, equal finite histories with delayed disagreement and an upper bound on later recharge. | `O/Review17/Res17Hamilton.lean#three_runs`, `O/Review17/Res17Reference.lean#cross_term`, `O/Review17/Res17Delay.lean#no_prefix_decoder`, `O/Review17/Res17Retention.lean#retention` |
| CL-320 | A common isometry needs hidden squared distance at least twice the released charge to reproduce the full separation, or at least the charge for the specified outlet with vanishing quiet occupation. Threshold silence alone is insufficient. | `C/PairBudget.lean#actual_distances`, `C/PairBudget.lean#cost`, `C/VanishingDark.lean#tradeoff`, `C/VanishingDark.lean#fixed_tail` |
| CL-321 | Separate calibration using four phase samples, known spacing ratio and affine drift. No absolute unit follows. | `C/ClockRatio.lean#normalized_unique`, `C/ClockRatio.lean#sample_invariant` |

For the two clock readings and the four-slot frame see `O/ClockGeometry.lean#clock_interval` and `O/Review17/Res17Frame.lean#four_reads`. The spin comparison `O/Review17/Res17Frame.lean#spin_delay` concerns one shifted pulse. It supplies no general spin law for the detector.

The stability arguments in the paper use ordinary real inequalities. The supplied Lean witnesses also use algebraic parameterizations. The comparison does not derive the contact from the common linear return, identify its outputs with physical work, or produce a material click.

## Reproduction boundaries

- Run `python3 check_numbers.py` for selected independent calculations and `python3 -B check_log.py` for the archived Python checks. The latter handles the historical module-count check (498 versus 501) in a temporary copy. Neither command replays Lean.
- CL-322 concerns the drivers for §8.8. See `R/execproof/DecimalSpec.lean#native_spec` and `R/execproof/DecimalSpec.lean#gain_spec`. The separate comparison against the Lean library parser, `X/CompareDecimal.lean#decimalUtf8_eq`, is in `knowledge/reports/PAPER_E/parser_reference/` (X) in the review ZIP. It inherits `Classical.choice`. The native drivers do not import it.
- CL-323 supplies certificate-building automation used in CL-320. See `C/NativeRingMacro.lean#finish` and `C/RingExamples.lean#loaded_distance`. The study does not change the earlier certificate-only gate.
- For Lean 4.35.0 prerequisites consult `R/README.md`, `R/links/README.md`, `O/README.md` and `C/README.md`. The archived extracts omit the full production dependency graph. This crosswalk verifies source locations and names, without claiming a fresh kernel replay, catalogue acceptance or independent review of the new paper.

## Additional anchors for the new exposition

- §2, silent exterior test. See `O/ClockCharge.lean#exact_release` and `O/ClockCharge.lean#no_exterior_switch`. A delayed exit can already be present before the tested exterior is added.
- Appendix H, signed clock contrast. See `CL-303/4f509d89d3ae486f9e9bdbd95f8512ed/src/PhaseRead.lean#clock_quadratures` and `ClockDrift.lean#symmetric_lag` in the archived candidate subset and `C/ClockRatio.lean#normalized_unique`. The displayed real-coordinate derivation assumes the calibrated packet contrasts.
- The explicit bilateral realization of the live cell and the displayed Zorn multiplication are mathematical explanations of the mode formulas. No new Lean certification of this prose is claimed.
