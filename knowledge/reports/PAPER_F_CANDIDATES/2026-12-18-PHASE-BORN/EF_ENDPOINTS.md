# Paper E and Paper F | Where each result is introduced

This is a routing and review proposal for CL-127 through CL-171 from `5aa41e1` and the [CL-178 follow-up](autonomy/README.md). All are research drafts. The entries identify where to present the mathematics **after** independent verification and release. A file path, a successful replay or a CL number alone confers no paper approval.

[Source and replay index](EF_DRAFT_INDEX.tsv) · [Original calculation](REPORT.md) · [Time and sampling](EF_Born_and_Time.md)

## Reading across papers

**Foundation** supplies the tree and scalar conventions. Use the actual Foundation equation or theorem number once at the first use of a nonstandard convention. Give any new arity restriction locally. D1 supplies the balanced block and frame identities (CL-95, CL-99, CL-102, CL-103). E specializes the sibling Gram entries to the two-read obstruction (CL-108, P148). Cite B for the spectral test (CL-101). C supplies word and covariance facts (including CL-106). D2 supplies the CL-104 outlet and the actual CL-107 word. Those are references to specific objects, with no second construction in E or F.

**E** introduces the physical model choices, protected records, interventions and feedback. Keep a single local contact convention. On a given port let $u$ be the bank read, $r$ the incident read and $(a,q)$ the signed CL-104 coefficients with $a>0$, $q\ne0$, $a^2+q^2=1$. The next bank and emitted reads are $au-qr$ and $qu+ar$. Specifying which mode supplies $r$ distinguishes an empty port, a delayed port and an active return. Introduce the CL-100 compression, CL-105 decoder boundary, CL-108 read and CL-109 feeder here. Subsequent experiments can cite each local formula.

**F** uses D2’s CL-107 word and E’s CL-108 read for its sibling clock. It takes the response histories from E as input to phase sampling and counting tests. Retain the orientation, tick unit, window, initial preparation and any threshold or reset rule beside the formula. For example, in the unforced rotating outlet the fresh mass at tick $n$ is $q^2 a^{2n}$. Its two energies are that mass times $w(z^n x)$ and $1-w(z^n x)$ respectively, where $w(y)=(1+\operatorname{Im}(y^2))/2$ and $z,x$ are the unit multiplier and preparation. State this convention once. An accumulated crossing, a persistent signed correlation and an exclusive amplified event are three different predicates. None supplies the other two by definition.

**Cross-references.** At the first downstream use, name the input, recall just the operative identity and its hypotheses, and cite the source paper and theorem or equation. Cite that local line on subsequent uses. The CL numbers and Lean names below are stable review locators. Replace them with verified paper labels when typesetting. Do not invent equation numbers while the drafts are open.

## Ownership of results

The input column names the main mathematical dependencies. File-level imports, shared support files and the build order are in the [index](EF_DRAFT_INDEX.tsv). Several files contribute to more than one result. A reference to a CL in the input column can mean just one helper, as detailed below.

### [Counting, sampling and intervention](BRIDGE.md)

| Change | Home | Inputs | Endpoint to cite and scope |
|---|---|---|---|
| CL-127 | F | CL-91 | `variable_grid_trace` gives one count per step and complementary interior residues for a variable list on one fixed mesh. The seed and mesh are supplied. |
| CL-128 | F | CL-109, CL-129 mean helper | `interior_carried_exclusive`, `carried_pair_averages` and `reset_prefix_separation` separate carry from reset on the same weights. Use interior complementary rational seeds off one half for exclusivity, quarters for paired rates and eighths for the reset bounds on triples. |
| CL-129 | F | CL-104, CL-109, CL-128 mean helper | `siblingPhase_scaled`, `scaled_denominator_limit` and `diagonal_moment_limit` give the oriented scaled step $(0,4)$, denominator $(16,-8)$ and long-window moment $(4/5,2/5)$. Keep equal arity and the window hypothesis. |
| CL-130 | F | CL-107, CL-109, CL-129, CL-132 window helper | `calibrated_orbit`, `simultaneous_ledger` and `same_step_opposite_sides` bind the sibling cross term to a reversible two-quadrature outlet at arity at least three. The common tick and coupling are specified. |
| CL-131 | F | CL-108, CL-130 | `sharp_uniform_error` gives the best uniform error of one half for a single quadratic read with independently varying modes. `fixed_reference_exact` changes the reference hypothesis. |
| CL-132 | F | CL-128–130 | `no_double_iff`, `one_iff_apart`, `at_tie` and `eventual_threshold_obstruction` separate universal and fixed-rotation tests. Over all unit rotations nonnegative thresholds exclude double hits exactly when their sum is at least one. For the sibling rotation complementary thresholds give one hit under strict apartness from the limiting effect and zero at equality. No threshold distribution is derived. |
| CL-133 | F | CL-130, CL-132 | `two_bin_bound` and `no_stored_feedback` allow persistent fresh contributions while a stored-bin edit has no future effect under identical schedules. Contrast the active return in CL-159. |
| CL-134 | E | Protected reserve round | `packet_dark` and `coexist_forever` give a register-dark finite packet, a first one-sided write and subsequent coexistence. This example uses two initial time slots. |
| CL-135 | E | CL-102, CL-104, CL-129 scalar helper | `mutual_opposite`, `exact_suppression` and `no_double_cancellation` compare selected cuts and ordered writers at matched budgets. Order and chosen mode remain inputs. |
| CL-136 | E | Additive cut words | `threshold_compensation` and `finite_alphabet_obstruction` constrain both signs of a perturbation with common operations. The silent control needs a regional baseline. |

### [Access and competing histories](ACCESS.md)

| Change | Home | Inputs | Endpoint to cite and scope |
|---|---|---|---|
| CL-137 | E | CL-135 | `actual_motion_cost` measures the squared change of the residual. `persistent_competitor` fixes one rival for every one-label history with positive durations. Its lower bound can decay to zero. |
| CL-138 | E | CL-137 | `access_iff` gives recovery with at most one unvisited coordinate using signed reads. `first_swap` witnesses ambiguity at two hidden sites. A zero-duration query still observes a sign. |
| CL-139 | E | CL-137 | `no_exclusive_history` requires full state and update symmetry, including memory. `opposite_read_bias` and `one_tick_return` distinguish order and relative clock effects from equal input energies. |
| CL-140 | E | Protected separated cuts | `partial_cost` and `register_threshold_survives` bound suppression by leakage of the separately evolved mark. Exact retention precludes that route to an orthogonal edit. |
| CL-141 | F | CL-129, CL-137–138 | `finite_dwell` and `positive_other` allow either chosen first channel to take a majority while other directions can still emit. Count each fresh contribution once. |
| CL-142 | F | CL-141 | `opposite_bias` gives a finite signed imbalance **including** the alternating potential remainder. The long-run argument in ACCESS is analytical. A mixture over starting orders adds a law. |

### [Ground modes, phase and duration](DURATION.md)

| Change | Home | Inputs | Endpoint to cite and scope |
|---|---|---|---|
| CL-143 | D2 | O6 arm transport | `ff_o6_vac_fixed_mode_limit`, `ff_o6_vac_finite_form_gap` and `ff_o6_vac_forward_not_on_ray` identify a fixed-arm ground read and its displacement. There is no global vacuum assertion. |
| CL-144 | D2 | CL-143, CL-104, CL-129 scalar helper | `ff_o6_age_reconstruct_cut` and `outlet_age_clock` recover occupation and age from admissible windows. `phase_visible_after_two` tests paired ports. Energy alone loses the sign. |
| CL-145 | F | CL-107 | `ff_fixed_phase_actual_orbit` transports two calibrated signed reads on every ambient state under one sibling word. `ff_fixed_phase_actual_base_only_failure` tests the missing quadrature. |
| CL-146 | F | CL-145 | `ff_phase_actual_four_dark` and `ff_phase_three_dark_attained` give the exact zero-run boundary with the sharp example at arity above two. A positive detection threshold changes the problem. |
| CL-147 | E | CL-104, CL-144, bare split from CL-130 | `permanent_iff` gives extinction exactly at $x+ay=0$ for the mirrored input $xw_0+yv_0$. `cl104_live_probe` shows the contact can respond to a new input. The CL-107 comparison belongs with CL-145 in F. |
| CL-148 | E | CL-104, CL-144 | `stop_iff`, `no_one_sided_tail` and `temporary_dark` give joint stopping at $y=-a$ and revival at $y=q^2/a$ for $v_{A,0}+y v_{B,0}$ in order A then B. Both inlet ladders start empty. |
| CL-149 | F | CL-129–130, CL-147–148 | `budget`, `tradeoff`, `dwell_formula` and `time_limit` tie sign-sensitive channel totals to energy-weighted residence. The strict comparison uses y=+a and y=−a from round two. The circle zero test begins with round three. Contact rounds have no supplied conversion to laboratory time. |

### [Finite word tests](feedback/README.md) and [moving contacts](moving/README.md)

| Change | Home | Inputs | Endpoint to cite and scope |
|---|---|---|---|
| CL-150 | C | D1 sibling projections, CL-21 | `ff_switch_block_minimal` gives a minimal invariant linear span with four generators. `ff_switch_block_third_cut_breaks` needs arity at least four. Linear span and reachable orbit differ. |
| CL-151 | C | CL-150 | `ff_transfer_ledger` and `ff_transfer_fixed_word` give the two transfer energies and next-contact return after a zero on the specified two-reflection word. |
| CL-152 | C | CL-150 | `future_orbit` and `four_after_history` use free alternative continuations. `sharp_ternary` tests depth two. No single schedule is guaranteed to realize all probes. |
| CL-153 | C | CL-21, CL-150–151 | `rank_step` and `any_word` bound exact silent runs for a fixed period. `sibling_rigidity` concerns a pairing-preserving choice between two specific reflections. |
| CL-154 | D2 | CL-104, CL-153 | `no_adaptive_outlet` and `no_decoded_history` separate the early outlet trajectory from finite fixed cut resources. Preserve the full history or specified decoding test. |
| CL-155 | C | CL-103, marked projections | `ff_full_marked_equal_child_share`, `ff_full_marked_word_parity` and `ff_marked_family_minimal` describe the hidden collective lift. Use the marked projections and the parity sign of the actual word here. |
| CL-156 | E | CL-104 | `probe_orth`, `strict_filter` and `edit_one` construct the nested subspaces silent on the first probes and a single response edit. The projections are diagnostic. |
| CL-157 | F | CL-156, CL-129 | `minimum_bank_cancellation` and `cost_mass` turn the attained coherent subtraction cost into window bounds. E supplies the probe ledger. The cost is input energy. |
| CL-158 | E | CL-148 | `shifted_contact`, `both_forever` and `stored_no_feedback` give a delayed contact with one initial cancellation and two recurring reads despite arbitrary old outgoing slots. |

### [Return](loop/README.md), [region](sector/README.md), [identity](identity/README.md) and [autonomy](autonomy/README.md)

| Change | Home | Inputs | Endpoint to cite and scope |
|---|---|---|---|
| CL-159 | E | CL-104, CL-148 | `round_reads` and `direct_feedback` give the competing read change $-tq^2$ under an edit $tX_1$. The inverse lateral word returns a specific mode. The order is supplied. |
| CL-160 | E | CL-159 | `full_return_state`, `no_two_dark` and `orbit_ledger` give exact concentration, regeneration and the clean-sector balance. For the two-round obstruction the right inlet must be empty in both rounds. The tuned input already contains a returning component. |
| CL-161 | E | CL-159, CL-104 scaling | `scaled_return_energy` gives $P^4 q^4\to256$ for one regenerated energy. It gives no cumulative leakage estimate. |
| CL-162 | E | CL-160, orthogonal split | `retention_bound` and `component_no_edit` exclude a separate orthogonal read edit under exact retention of the full component energy. Joint encodings require their own test. |
| CL-163 | E | Stored regional probes | `probe_regional_pair` and `probe_coefficients` preserve regional pairings and resolve sign on two marks. The two-mark span need not be invariant. |
| CL-164 | E | Binary nested site, five-reflection involution | `actual_word`, `reads` and `orbit_regional_pair` give the two-column rotation and persistence at return epochs on the selected site. The word is supplied. |
| CL-165 | E | CL-164 | `phase_reappears`, `two_dark_implies_pair_dark` and `intermediate_crossing` separate the tuned return, exact two-read test and primitive-time crossing. |
| CL-166 | E | CL-164 | `orbit_complement_energy` and `outside_edit_invisible` give the exterior constraint at return epochs. Intermediate contacts are outside the assertion. |
| CL-167 | E | CL-159–160 | `tail_fixed`, `label_orbit` and `active_edit_changes_fresh` separate invariant older modes from the younger active mode of the same outlet. The whole outlet can leak. |
| CL-168 | E | CL-167, CL-104 | `source_empty`, `capture_reads` and `capture_label` create the retained correlation from an initially output-empty bank and two inlet modes. Three forward contacts precede the return. |
| CL-169 | E | CL-167–168 | `label_phase_pair`, `label_not_sufficient` and `invariant_probe_edit_silent` separate phase dependence, predictive insufficiency and the independent edit control. Changing the source can change the bank too. |
| CL-170 | E | CL-168 | `tuned_dark_then_regeneration` and `tuned_label_feedback_ledger` exhibit simultaneous persistence and regeneration for one tuned source. A vanishing coordinate gives no exclusive event. |
| CL-171 | E | CL-168, CL-170 | `scaled_tuned_label` and `scaled_tuned_return_energy` give fourth-power limits 1024 and 256. `unscaled_tuned_label` tends to zero even with arity-dependent return epochs. |
| CL-178 | E | CL-104, CL-159, CL-168 | `no_pair_preserving_splice` and `no_common_step` rule out one pairing-preserving full-state step reproducing acquisition and return on this family. The obstruction uses just $U$ and $H^3 W_1$. It leaves larger clock spaces and output-only simulation open. |

## How to integrate without circular references

1. **Keep shared scalar facts upstream.** The CL-129 source contains `native_outlet_amplitude_pos`, `native_outlet_survival_interval` and the emission scaling. Bind them to D2's CL-104 outlet together with `bare_split` from CL-130. This gives CL-135, CL-144, CL-147 and CL-161 their inputs without citing F's later phase limit. Keep the projection and word-parity identities (including `c107_parity_unit`) with the corresponding algebra in C. D2 applies them to CL-107 before F interprets the clock. In F apply `cl107_read_increment` after CL-145 as the comparison with E's CL-147.
2. **Follow file order for adoption.** The apparent CL-128/129 cycle splits into sampling arithmetic, counter control and the positive sibling comparison. The CL-130/132 cycle splits into window arithmetic, coupled reads and the threshold law. `actual_moment` in `NativeEventWindowDraft.lean` supplies the concrete CL-129 specialization. [ReferenceIncrementDraft.lean](ReferenceIncrementDraft.lean) supplies `reference_increment_from_registers` alongside CL-129. Both helpers are now linked in the CL-129 source field. No duplicate obligation is needed for either specialization.
3. **Keep each shared source once.** The index lists all relevant CLs per file. The 71 native files are in one valid import order, followed by two historical comparison files. The latter preserve provenance for CL-128 and CL-129. Exclude them from native builds. Every file's SHA-256 agrees with its indexed replay evidence. This inventory check is distinct from an independent review of the statements.
4. **Audit the interface before promotion.** In E an old tail correlation can persist while the port regenerates. F may consume this as a counterexample to identifying the retained label with the next fresh read. CL-178 further rules out one simple autonomous realization of that exact protocol. A positive bridge to an event law would still have to derive the preparation, switching mechanism, observable and sampling rule. None of these can be inferred from a fourth-power energy limit or a supplied threshold alone.
