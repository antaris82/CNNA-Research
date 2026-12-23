# Audit of the detector readout and event labels

Internal verification by OpenAI for the Paper E extension. This note addresses the inventory supplied by Claude for `c2b812c5`. It makes no claim of external review of the extension. The earlier packet, readout and spacetime analyses have different domains.

## A serial choice need not imply communication

Take one normalized pair of inputs per block. The price is one. Let $u=r_A+w_A$ and $v=r_B+w_B$. The existing rational `ffDRPSerialStep` pays A if $u\ge1$, otherwise pays B if $v\ge1$, otherwise pays neither. Each payment removes one from its own balance. Empty balances and a first pair $(1/2,1/2)$ give silence and two half balances.

**Local implementation.** Suppose each subsequent pair sums to one. The balances after the silent block sum to one. Thus $u+v=2$, and the disjoint possibilities are

$$
u\ge 1,\ v\le 1
\qquad\text{or}\qquad
u<1,\ v>1.
$$

Exactly one payment restores the invariant. A can use $u\ge1$ and B can use $v>1$, each with its own inputs and residual. `SerialLocal.unit_step` and `local_word` prove equality of output words **and final residuals** for each arm on every such finite rational input. There is no need to observe the other arm on this domain. The comparators already differ at equality. That asymmetry has been installed in the detector specification. It has no derivation from identical apparatus states.

**Static control.** With repeated equal halves, A and B independently applying H6 both fire on alternate blocks. In the serial version the tie after the second pair leaves balances $(0,1)$, followed by $(1/2,1/2)$. `SerialStatic.static_word` proves silence followed by arbitrarily many AB cycles. The B residual at the tie violates the strict upper bound of H6. These two rules therefore have different static controls even though the same initial balances and input weights were used.

**Limits of locality.** Allow nonnegative pairs with total at most one. After the first balanced pair, compare second inputs $(1/2,1/2)$ and $(0,1/2)$. B sees exactly the same history but receives different labels. `SerialStatic.no_b_only` rules out any function of B's input history alone, on this larger class, reproducing B's serial payments. The two histories do not both lie in the fixed-total class. This is a statement about functions of data. It establishes no laboratory signalling law.

**Rotating input.** The original function in `Phase3_0183.GenesisDRPSerialCounter` has rational arguments. In the ideal model, $w_A(1)=1/2-3\sqrt7/16$ is already irrational. `SerialExtension.first_irrational` proves this exclusion. The new `step` uses the project's decidable quadratic coordinates and `conservative` proves exact agreement on rational inputs. On the unit ideal orbit with empty balances the independent steps are initially silent and post-silent pulses are exclusive by `PhaseBalance.pulse_pair`. If A spends, B would have spent nothing, so skipping B's test does not change B's balance. If A does not spend, the serial and independent B tests agree. Induction gives `bank_identity` and `signal_iff` for every block. The theorem `recorded` transfers the ideal ordered coincidence identities for any lag and the three limits at lags 0, 1 and 2. This proof uses previously established independent exclusivity. The agreement concerns block payments only, without an early/late label, herald time or physical reset. It does not derive H6 from the motion of the registers.

## Scope of the proposed exclusions

| Source | What the proof restricts |
|---|---|
| `GenesisDRPExactRealDrain.ff_drp_exact_real_unit_drain_iff_lpo` (file, theorem) | Existence of an exact integer and residual in $[0,1)$ for **every** native real $x\in[0,1]$ is equivalent to LPO. This is a logical equivalence. A positive gap suffices for deciding which side of a boundary an approximation lies on. A certified equality or a decidable algebraic input can handle a tie without such a gap. |
| `GenesisDRPMetastability` | On the specified protected linear rounds with both energies bounded by $M$, $4M E(u)<q^2$ excludes a positive projected-energy release of size $q$. On an exactly dark ready cut the output energy is at most $E(u)$. These inequalities concern that readout. |
| `LocalVeto.no_local_veto`, `no_budget_veto` | The locality and ready-acceptance hypotheses are essential. An equal visible prefix can hide an older entry. A budget measurement of the stated kind does not remove that ambiguity. |
| [FeedbackGeometry](https://github.com/antaris82/CNNA-Research/blob/c2b812c505f7f1423e61d33a2b90ebf94d42416a/PHASE_III/Phase3_0249/CR89f8fc4fFeedbackGeometry.lean) | For the specified `Feedback.Step`, the virgin and primed test states have pairing 2 and squared distance 2. Their two outputs have pairing 0 and squared distance 6. This excludes a single pairing-preserving map for those transitions. Other dynamics require a separate argument. |

None of these results supplies a metastable detector with a priced write and reset. The local comparator theorem above concerns a mathematical rule on block totals. Its tie behavior is particularly sensitive to perturbations.

## Checks on the prior package

The following are targeted content checks against the earlier manuscript and the native statements and proof steps. They are separate from Claude's compilation records. They do not constitute a line-by-line external audit.

* The angle construction and its uniqueness concern the native quadratic domain. The identification with ordinary $\arccos/\pi$ uses the double-angle branches in the paper. `LagPhase.d_add` and `aperiodic` use the actual native turn and its nonreturn. The high- and low-cut means and the shifted parity pairing in `LagLimits.mean_two` are needed for the second delay. `LagExperiment.event_iff` compares B in block $k+1$ with A in $k+1+\ell$. `finite_realization` allows the refinement bound to depend on the record length.
* Run `python3 audit_lags.py` for an independent integer-sign calculation using the double-angle recurrence. It matches Figure 1 through block 20 and gives $0,474,939$ for 2,047 common anchors and two tail blocks. The last printed values are floating-point evaluations only. The limits use the Lean proof.
* `ScreenRegister`, `ScreenLag` and `ScreenMeter` operate on a quadratic representation of the register data. `LagFrame` transports the analyzer and the cumulative reading together and holds the block labels fixed. Even the frame-dependent family in `recorded_in_every_frame` does not identify a moving detector, a time gate or a position. `StaticPreload.preload_exclusive` requires maximality and the initial half-interval condition. The serial comparison above changes maximality.
* `PacketAge.age_iff` assumes a nonzero packet for age recovery. `MemoryTrain.shows_iff` concerns encoded Boolean histories. `reset_ambiguity` shows why a zero oldest packet matters for general trains. With one visible write per round, the write at $r<n$ has age $n-1-r$ at boundary $n$. An origin and a write schedule are needed to turn age into a block index. `MemoryDuration.additive_duration_zero` excludes a duration based solely on a function of the two norms squared and their pairing on the single-packet orbit. This does not exclude counting resolved shifts.
* [Guerreiro et al., Experiment and Figs. 2–3](https://arxiv.org/pdf/1204.1712) distinguish the approximate detector baseline from the fibre lengths. Under unchanged remaining delays, moving a 50 ns delay from A to B increases the difference B minus A by 100 ns nominally. The quoted 1 ns matching accuracy and the 1 ns TDC coincidence window have different meanings. The stated jitter figures alone do not prove compact time support. Detector opportunities in one heralded trial differ from the ordered block lags above.

## Reproducing the declaration count difference

In Lean 4.35.0, import Lean and the same 33 compiled modules, first in the order of the supplied Claude probe, then in the order of the prior package's `evidence/build.log`. Filter `env.constants.map₁` by `env.getModuleIdxFor?` and retain only the names attributed to those modules. Comparing the sorted pairs of name and declaration kind gives 1,409/481 and 1,410/482 declarations/theorems respectively. The sole difference is the generated equation theorem `LocalStar.Rootless.r173RotationNorm.eq_1`. Its owner is `Trajectory` in the first ordering and `ScreenTransport` in the second. The former module predates the package. This explains the discrepancy without changing the mathematical source.

The three new modules use native Lean 4.35.0. Compile `SerialStatic` before `SerialLocal`, and `SerialExtension` after the previous package's `LagFrame`. Both entry paths require `Phase3_0183.GenesisDRPSerialCounter`. All three compiled with warnings as errors and passed individual kernel replay. The checked main declarations use only `Quot.sound` and, on some paths, `propext`.
