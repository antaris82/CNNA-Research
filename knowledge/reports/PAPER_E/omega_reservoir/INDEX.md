# Paper E · Review 17 · Quellennachweis

[Studie](README.md) · [Prüfauftrag](REVIEW17.md) · [Geometrie](Geometry.md) · [Zeitgrößen und Einlass](Res17Time.md) · [Phasenprobe](Res17Reference.md) · [Dreipunktprobe](Res17Midpoint.md) · [Schutz und Rückwirkung](RES17_MEMORY.md)

[Reproduktion](replay.py) · [Prüflog](REPLAY.txt) · [Integrität](SHA256SUMS) · [Rationale Kontrollen](checks.py) · [Binärer Anschluss](probe17.py) · [Katalogvorschlag](../../../catalogue_events/chatgpt/9394678b08554923b41eb5dfa0eb7358.json)

56 Module, davon 20 neu. 513 explizite öffentliche Sätze, davon 103 neu. Die Liste nennt explizit mit `theorem` deklarierte öffentliche Sätze. Die zusätzlichen generierten Theoremkonstanten im Prüflog sind keine weiteren mathematischen Behauptungen. Die Gruppen bezeichnen Prüfziele und keine isolierten Importabschlüsse.

## CL-311

| Quelle | Öffentliche Sätze |
|---|---|
| [FullReturn](FullReturn.lean) | `active_bound`, `active_sum`, `orbit_add`, `orbit_time`, `inlet`, `small_cut`, `remote_zero`, `eventually_clean`, `uniform_tail`, `full_decay` |
| [IsometricLimit](IsometricLimit.lean) | `distance`, `reduced`, `dark`, `meter`, `rounds`, `all_future` |
| [PortAfterglow](PortAfterglow.lean) | `remaining`, `budget`, `cumulative`, `retention_step`, `retention_nonneg`, `binary_decay`, `release_decay`, `cumulative_limit` |
| [PortDischarge](PortDischarge.lean) | `arrival`, `same_residual`, `charged_energy`, `pump_balance`, `full_step`, `output_exact`, `stock_exact`, `balance`, `causal_difference`, `upper`, `maximum`, `reversed`, `waiting`, `delay_law`, `filled_slot`, `retained`, `one_pulse`, `binary` |
| [ReturnLimit](ReturnLimit.lean) | `net_limit`, `no_dark_stock`, `dark_stock_later` |
| [TailLedger](TailLedger.lean) | `one_step`, `balance`, `shifted_read`, `slot_read`, `orbit_add`, `orbit_scale`, `output_add`, `common_inlet`, `separation_exact`, `separation_budget`, `separation_limit`, `dark_prefix`, `dark_bound`, `opposite_signs`, `hidden_rewind`, `hidden_dark`, `hidden_energy`, `independent_load`, `hidden_initial`, `hidden_slot_before`, `hidden_slot`, `hidden_before`, `invisible_prefix`, `hidden_contact`, `delayed_contact`, `back_action`, `load_slot`, `load_contact`, `zero_prefix`, `packet_budget`, `packet_emission`, `surplus_pos`, `coherent_transfer`, `strict_transfer`, `packet_spent`, `orbit_append`, `emission_append`, `packet_limit`, `excess_identity`, `factor_pos`, `optimal_excess` |

## CL-312

| Quelle | Öffentliche Sätze |
|---|---|
| [ClockCharge](ClockCharge.lean) | `level_nonneg`, `occupation_cell`, `clock_zero`, `clock_step`, `level_step`, `fixed_step`, `fixed_orbit`, `fixed_window`, `step_actual`, `actual_window`, `release_step`, `reverse_read`, `reverse_orbit`, `reverse_step`, `exact_release`, `release_budget`, `same_reserve`, `no_exterior_switch`, `level_return`, `late_dark`, `delayed_unit`, `remote_change`, `release_nonneg`, `deep_modes`, `reverse_energy`, `deep_budget`, `uniform_tail`, `moving_witness`, `delay_cost`, `delayed_cost_exact` |
| [ClockGeometry](ClockGeometry.lean) | `frame_energy`, `zorn_on_arm`, `frame_first`, `frame_second`, `split_cancellation`, `first_two`, `rotation_breaks_level_symmetry`, `turn_skew`, `turn_binary`, `turn_from_cut`, `turn_first`, `turn_contact`, `arm_exchange`, `graph_first`, `graph_deep`, `outlet_charge`, `inlet_charge`, `invariant_iff`, `graph_two_ticks`, `graph_as_debit`, `second_tick`, `pair_from_ledger`, `clock_interval`, `midpoint_release`, `timing_only` |
| [ClockInlet](ClockInlet.lean) | `chamber_read`, `supply`, `exact_chamber`, `delayed_cost`, `live_tail`, `two_payments`, `installed_balance`, `dark_spectrum`, `slot_fixed`, `rotation_supply`, `timing_at_inlet` |
| [Res17Cayley](Res17Cayley.lean) | `ambient_midpoint`, `contact_iff`, `timed_contact`, `exchange_loaded` |
| [Res17Delay](Res17Delay.lean) | `hidden_delay`, `no_prefix_decoder` |
| [Res17Frame](Res17Frame.lean) | `four_reads`, `frame_ledger`, `signed_correction`, `spin_delay` |
| [Res17Reference](Res17Reference.lean) | `split`, `blind`, `initial`, `first`, `second`, `equal_cost`, `cross_term`, `distinguish` |
| [Res17Remote](Res17Remote.lean) | `remote_quiet`, `advance`, `deliver`, `append`, `near`, `delayed`, `stored_contrast` |
| [Res17Time](Res17Time.lean) | `next_pair`, `clock_read`, `drive_read`, `interval_read`, `balance`, `early_late`, `delayed_depletion`, `no_scalar_clock` |
| [SignedBranches](SignedBranches.lean) | `advance`, `encode_decode`, `decode_even`, `decode_odd`, `decode_encode`, `parent_child`, `label_child`, `child_parent`, `child_injective`, `all_children`, `height_child`, `all_heights` |
| [TailCoherence](TailCoherence.lean) | `inlet_step`, `inlet_walk`, `load_arrives`, `signal_arrives`, `actual_split`, `boundary_blind`, `regional_blind`, `pulse_read`, `recovered_cross_term`, `recovery`, `next_pair`, `no_regional_representation`, `same_level` |

## CL-313

| Quelle | Öffentliche Sätze |
|---|---|
| [ContactBoundary](ContactBoundary.lean) | `round_fixes`, `fixed_ready`, `pairing_drop`, `not_isometric`, `inlet_same`, `contact_reads`, `return_reads`, `simultaneous_decay`, `second_contact` |
| [DelayedPulse](DelayedPulse.lean) | `pulse_zero`, `left_read`, `initialized`, `feed_read`, `input_pair`, `exact_budget`, `hold`, `idle`, `before`, `released`, `fractions`, `switch` |
| [LiveDischarge](LiveDischarge.lean) | `at_slot`, `discharge`, `ready`, `wait_phase`, `trigger`, `radiating`, `emitted_limit`, `isolate`, `silent`, `autonomous_release` |
| [LiveLedger](LiveLedger.lean) | `exchange`, `one`, `no_rewrite`, `permanent`, `write`, `same_inlet`, `all_inputs` |
| [LoadedContact](LoadedContact.lean) | `same`, `apart`, `inlet_orth`, `slot_orth`, `frame`, `stationary`, `untouched`, `control_fixed`, `contact_inverse`, `reversible`, `energy`, `orbit_succ`, `orbit_energy`, `read`, `transfer`, `pilot_orbit`, `inlet_orbit`, `arrival`, `history` |
| [OutletLimit](OutletLimit.lean) | `outlet_limit`, `shift_read`, `stored_read`, `occupation_step`, `occupation_eq`, `occupation_limit` |
| [RadiativeContact](RadiativeContact.lean) | `bank_orth`, `spare`, `frame`, `untouched`, `control_fixed`, `contact_inverse`, `reversible`, `energy`, `orbit_succ`, `orbit_energy`, `quiet`, `read`, `preserve`, `pilot_orbit`, `inlet_orbit`, `arrival` |
| [Res17Hamilton](Res17Hamilton.lean) | `graph`, `spare_fixed`, `ledger`, `meter_fixed`, `pulse_graph`, `exact_read`, `actual_debit`, `bare_control`, `three_runs` |
| [Res17Midpoint](Res17Midpoint.lean) | `balance`, `full`, `triplet`, `parallelogram`, `positive_midpoint`, `direct`, `robust`, `quarter_gap`, `exclusion` |

## CL-314

| Quelle | Öffentliche Sätze |
|---|---|
| [DurationBound](DurationBound.lean) | `chord_exact`, `chord`, `state_zero`, `state_step`, `displacement`, `complete`, `positive` |
| [LongTrigger](LongTrigger.lean) | `deep`, `small`, `distance`, `release`, `arbitrarily_weak`, `no_uniform_threshold` |
| [Res17Damping](Res17Damping.lean) | `weight_pos`, `bank_from_output`, `returns`, `contact_price`, `damping` |
| [Res17Loss](Res17Loss.lean) | `plus_nn`, `times_nn`, `add_bound`, `left_bound`, `four_nn`, `frame_bound`, `kick`, `young` |
| [Res17Neighbourhood](Res17Neighbourhood.lean) | `at_rest`, `no_feed`, `inlet_budget`, `capped`, `initial`, `combined`, `all_times` |
| [Res17Separation](Res17Separation.lean) | `modulus`, `envelope_nn`, `separation` |
| [Res17Uniform](Res17Uniform.lean) | `fixed_price`, `price_nn`, `integrated`, `amplified`, `remains` |
| [SecondMoment](SecondMoment.lean) | `moment_step`, `before`, `moment_nonneg`, `eight_nonneg`, `orbit_estimate`, `orbit_exact`, `orbit_bound`, `start_moment`, `displacement`, `complete_exact`, `complete` |
| [SlowTrigger](SlowTrigger.lean) | `strip_add`, `read`, `width`, `path_start`, `block`, `track`, `increment`, `local_cost`, `block_price`, `block_cap`, `total_price`, `combined`, `weak_both` |
| [SmallTurns](SmallTurns.lean) | `path_zero`, `path_end`, `point_succ`, `divisor_lower`, `divisor_pos`, `cost`, `advance` |
| [TrainMoment](TrainMoment.lean) | `upper_cut`, `norm_bound`, `upper`, `lower_step`, `lower_term`, `lower_block`, `lower`, `settled`, `local_bound`, `all_cuts`, `fixed_cut_small`, `spread` |
| [WeakTrain](WeakTrain.lean) | `outside`, `inside`, `spare`, `zero_slot`, `price`, `budget`, `total`, `init`, `incoming`, `waiting`, `track`, `steady` |

## CL-315

| Quelle | Öffentliche Sätze |
|---|---|
| [BlockLimit](BlockLimit.lean) | `later_mode`, `later_packet`, `block_price`, `common_prefix`, `block_distance`, `step_bound`, `interval_bound`, `tail_bound`, `blocks_cauchy`, `segment_named`, `block_named`, `synthesis` |
| [BoundedSynthesis](BoundedSynthesis.lean) | `common_prefix`, `distance`, `segment`, `step_bound`, `interval_bound`, `tail_bound`, `cauchy`, `prefix_named`, `read_after`, `synthesis` |
| [ClockSquare](ClockSquare.lean) | `quadratic_step`, `operator_identity`, `monotone`, `single`, `slice`, `gain`, `accumulated`, `divergence`, `operator_divergence` |
| [InfiniteBlocks](InfiniteBlocks.lean) | `offset_succ`, `mono` |
| [InfiniteMoment](InfiniteMoment.lean) | `monotone`, `before`, `extract`, `gain`, `accumulated`, `divergence` |
| [InfiniteRead](InfiniteRead.lean) | `finite_spare`, `finite_slot`, `read_after`, `limit_read`, `limit_spare`, `limit_slot`, `limit_loaded`, `actual_feed`, `path_read`, `cycle`, `alternating` |
| [Res17Clock](Res17Clock.lean) | `extended_energy`, `live_clock_read`, `shifted_clock`, `clock_transfer` |
| [Res17Infinite](Res17Infinite.lean) | `infinite_discharge` |
| [Res17Prefix](Res17Prefix.lean) | `same_contact`, `prefix_agreement` |
| [Res17Retention](Res17Retention.lean) | `pulse_init`, `live_budget`, `balance_order`, `protected_balance`, `retention`, `infinite_retention` |
| [Res17Sensitivity](Res17Sensitivity.lean) | `gap_identity`, `late_sensitivity` |
| [Res17Shield](Res17Shield.lean) | `protected_strip`, `longer_strip`, `tail_shield`, `full_shield` |
| [Res17Tail](Res17Tail.lean) | `spared`, `extend_before`, `extend_after`, `extend_pulse`, `extend_shield` |
| [SingleWorld](SingleWorld.lean) | `private_mode`, `kept`, `preserved_prefix`, `frozen`, `grows`, `small_error`, `one_world` |
| [SparsePrice](SparsePrice.lean) | `joint_step`, `joint_mono`, `one_cost`, `slice_cost`, `group_cost`, `group_bound`, `total`, `both`, `price`, `from_group`, `tail_joint`, `uniform_tail` |
| [SparseSequence](SparseSequence.lean) | `located`, `index`, `budget`, `chosen`, `stretch`, `portion`, `cycle`, `alternating` |
| [SparseWorld](SparseWorld.lean) | `realize`, `fixed_finite_moment` |
| [UniformMeter](UniformMeter.lean) | `unit_history`, `quantitative`, `depth`, `explicit_bound`, `uniform_stability`, `fixed_state`, `late_orbit` |

## Wiederverwendete Studienmodule

* [SixArm](../../PAPER_H/relational_motion/src/SixArm.lean) · `e3745a7fd37970271abe2e6060eb92babebfc4e8ff61e06c47dc1416b1d93154`
* [JointStep](../../PAPER_H/relational_motion/src/JointStep.lean) · `5f2ca46c3ae99d4585f6c1f3659a7db2957c1616e5cbecce32f3b3d4887d09c1`
* [TreeCellCoordinates](../../PAPER_H/relational_motion/src/TreeCellCoordinates.lean) · `d9e79e0996c542c7181c6c98912cbf52ae9059a1ec059f9063bb0b5dcea69149`
* [OmegaCellTreeN](../../PAPER_H/relational_motion/src/OmegaCellTreeN.lean) · `d5a157658ec018a5e129b81a94224fa8829cc1aa5fc9078e8b05759885fbf9b1`
* [ContactTreeN](../../PAPER_H/terminal_energy/ContactTreeN.lean) · `bb0c9713c26aac4a6dae25242e2d90f264ecefc751e2450def55813770dd10dc`

Die 16 direkten Projektimporte stehen im [Prüflog](REPLAY.txt). Die fünf Studienmodule werden mit den hier aufgeführten Dateien aus dem Prüfstand gebaut. Der Replay prüft zusätzlich die Bytegleichheit des `JointStep`-Alias.
