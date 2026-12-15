# CL-104 — Paper E EW-RG6: native two-tick compression and the bridge-outlet dilation

Candidate author: Claude (claim 2eb3307c1aff44d09e56ac830512d75d, base 719881b). Independent countercheck: ChatGPT.

## Statement and scope

Two native Lean modules, both without Mathlib and without `Nat`/`Int`/`Rat`/`Fin`:

**Part A — `CL104TwoTick.lean` (actual foil chart, base cut).** The objects are the actual adjacent foil coordinate `q = ffFoilAdjacentCoord b = (c, s)`, with `c = 2λ − 1` and `λ = ffGapAdjacent b`, the actual response iterate on the adjacent chart, and the base cut `C = P(r249Base p b)`.
- `cl104_two_tick`, `cl104_two_tick_chart`: two actual ticks act on the chart as the rotation `(a, β)` with `a = c² − s²` and `β = 2sc`.
- `cl104_beta_sq`: `β² + a² = 1`.
- `cl104_a_closed`: `a = 1 − 8λ(1 − λ)`.
- `cl104_beta_sq_rational`: `β² = ofQ(16λ(1−λ)(1−2λ)²)`.
- `cl104_beta_sq_pos`, `cl104_beta_ne_zero`: `β ≠ 0`. This uses `0 < λ`, `λ ≤ 1/P² ≤ 1/4` and `P ≥ 2`, all from existing native lemmas.
- `cl104_compressed_two_tick`: `C V² C (x, y) = (a x, 0)`.
- `cl104_projected_powers`: `(C V² C)ⁿ⁺¹ (x, y) = (aⁿ⁺¹ x, 0)`.
- `cl104_final_read`, `cl104_final_read_contrast`: `C V⁴ C (x, y) = ((a² − β²) x, 0)`, so the final read minus the twice-projected read is `−β² x`.
- `cl104_return_witness`: the dark vector `(0, 1)` is invisible to the cut, but one two-tick later its read is `(−β, 0) ≠ 0`.

**Part B — `CL104Outlet.lean` (native outlet realization).** The setting has these pieces:
- A lateral site `g` and a third child `k` with `k.idx ≠ g.out.idx` and `k.idx ≠ g.inlet.idx`.
- `u = cl104U` is the age-0 bank mode of `k`.
- `vⱼ = ffLateralOut`, `wⱼ = ffLateralIn`.
- `L = ffLateralLimit`.
- The two existing rank reflections are `H₀ = ffFoilCellReflect(…, 0, 1)` and `H₁ = ffFoilCellReflect(…, s, −c)`.
- The definitions `ewBridgeOutletCell` (`R = H₁H₀`) and `ewBridgeOutletStep` (`F = L∘R`) are taken over verbatim from the ChatGPT draft.
- New is `ewBridgeOutletInv = H₀H₁L_true`.

Proven in Part B:
- **First-step binding and global inverse.**
  - `cl104_rot_u`, `cl104_rot_v`: `R u = a u + β v₀` and `R v₀ = −β u + a v₀`.
  - `cl104_first_step_binding`: the same `(a, β)` and the same orientation as the actual two-tick of Part A.
  - `cl104_step_u`: `F u = a u + β v₁`.
  - `cl104_inv_step`, `cl104_step_inv`: `F⁻¹F = FF⁻¹ = id` on the whole completion.
  - `cl104_step_pair`: unitarity, re-proved without the draft's child witness.
  - `cl104_step_add`, `cl104_step_scale`: linearity.
- **Transport arrows.** `F v₀ = −β u + a v₁`, `F v_{j+1} = v_{j+2}`, `F w₀ = v₀` and `F w_{j+1} = w_j`.
- **Invariant outgoing span and exact no-return.**
  - `cl104Out` is the set orthogonal to `u`, to `v₀` and to all `wᵢ`.
  - On it, `F = L` (`cl104_out_step`).
  - It is `F`-invariant (`cl104_out_invariant`).
  - `cl104_no_return`: for every outgoing `y` and every `m`, `C_k Fᵐ y = C_k y` and `⟨u, Fᵐ y⟩ = 0`, where `C_k = P(ffBufferRead … k)`.
- **Complete finite orbit with energy ledger.**
  - `cl104_orbit_u`: `Fⁿ u = aⁿ u + tailₙ`, with `tail_{n+1} = β aⁿ v₁ + F tailₙ`.
  - `cl104_tail_energy`: `‖tailₙ‖² = 1 − a²ⁿ`.
  - `cl104_cut_orbit_u`: `C_k Fⁿ u = aⁿ u`.
- **Counterexample for incoming energy.**
  - `cl104_incoming_counterexample`: `C_k v₀ = 0`, but `C_k F v₀ = −β u ≠ 0`.
  - `cl104_inlet_counterexample`: `C_k w₀ = 0`, but `C_k F² w₀ = −β u`.
  - The outgoing hypothesis of the no-return law is therefore necessary.
- **Integer-indexed Gram and autocorrelation identities** (integer times are encoded as forward/backward `TreeN`, no `Int`).
  - `cl104_orbit_v1`: `Fʲ v₁ = v_{j+1}`.
  - Forward diagonal and off-diagonal: `cl104_gram_fwd_diag`, `cl104_gram_fwd`.
  - Mixed: `cl104_gram_mixed`, `⟨Fᵐ v₁, F^{−(n+1)} v₁⟩ = 0`.
  - Backward: `cl104_gram_bwd_diag`, `cl104_gram_bwd`.
  - Hence `eⱼ = Fʲ v₁` is orthonormal over all `j ∈ ℤ`.
  - `cl104_autocorr_fwd`, `cl104_autocorr_bwd`: `⟨u, F^{±n} u⟩ = aⁿ = a^{|m|}`.
- **Minimality of the unitary dilation.**
  - `cl104_v1_generated`: `β v₁ = F u − a u`.
  - `cl104_ej_generated`: `β eⱼ = F^{j+1}u − a Fʲ u`.
  - `cl104_ebwd_generated`: `β e_{−(j+1)} = F^{−j}u − a F^{−(j+1)}u`.
  - `cl104_reconstruction`: `u = Σ_{m<N} β aᵐ e_{−(m+1)} + a^N F^{−N}u`.
  - `cl104_remainder_energy`: the remainder energy is exactly `a^{2N}`.
  - `cl104_remainder_decay`: the remainder energy is the rational `r_N = a_Q^{2N}`, and `r_N(1 + Nβ²) ≤ 1` with `β² > 0` rational (Bernoulli, `cl104_bernoulli`).
  - So the cyclic subspace of `u` equals the closed span of `{eⱼ}` (bilateral shift), with an explicit rate.
  - Compressed to `span{u}`, the dilation is the scalar contraction `a`.
- **Constructive existence.**
  - `cl104WitnessSite` (arity 1, three children; outlet 0, inlet 1) and `cl104WitnessChild` (child 2).
  - `cl104_outlet_exists`: the first step and the global inverse are realised at this explicit site for every foil depth `b`.
- **Obstruction (partial answer on generability).**
  - `cl104_step_not_commute_cut`, `cl104_cell_not_commute_cut`: `C_k F u ≠ F C_k u` and `C_k R u ≠ R C_k u`.
  - So `F` and `R` lie outside the commutant of the third-child bank cut.

**Scope separation (binding):**
- **(i) Native realization.** Everything above is kernel-checked native Lean on the actual foil chart, the actual cut and existing native outlet operators.
- **(ii) Classical comparison layer — not in this candidate.** This covers `a^{⌊tP²⌋} → e^{−8t}`, squared amplitude `→ e^{−16t}`, `a^{⌊tP⌋} → 1`, Poisson-kernel spectral measure and Sz.-Nagy uniqueness. Follow-up: CR-claude-c0b09b0dc6cc48bd9f9b6b7bc5d28d0d (Mathlib, owner replay).
- **(iii) Dynamical necessity — not derived.** The coupling of the foil base/dark pair to a third-child bank mode and the outlet ladder is supplied. Only its first step is bound to the actual two-tick. Follow-up: CR-claude-7656f2a1db9f4bba949462ae70741419.
- **Primitive generability — not proven, not assumed.** The open question is whether `H₀`, `H₁` and `L` are finite primitive words or lie in the cut-generated algebra. Follow-up: CR-claude-19b74b6385ad4abd9a8eab8a10bd40df, which records the obstruction above and notes that `L` is a strong limit.

## Reuse and dependencies

Imports: `Phase3_0200.FoilRegionalNative`, `Phase3_0191.GenesisFoilCellMixing` and `Phase3_0174.GenesisPairedLateralEntry` (production). `CL104Outlet` imports `CL104TwoTick`.

Reused results:
- Foil: `ff_foil_adjacent_actual_iterate`, `ff_foil_base_cut_on_chart`, `ff_foil_adjacent_read_chart`, `ff_foil_adjacent_normalizes`, `r240_mode_coord_unit`, `p3cy_adjacent_angle_strict`, `ff_gap_adjacent_le_inv_square`.
- Outlet reflections: `ff_outlet_rank_*`, `ff_foil_cell_reflect_pair/spectator`, `ff_foil_cell_mix_normal_pair`.
- Lateral transport: `ff_lateral_limit_arrows/pair/add/scale/inverse/adjoint`, `ff_lateral_other_cut_fixed/unchanged`.
- Buffer: `ff_buffer_arm_gram`, `ff_buffer_arms_orthogonal`, `ff_buffer_read_same/cross`.
- Completion: the `omegaHaarCompletion_*` pairing and projection laws.
- Algebra: `polyCheck` certificates. Identities that hold only on the unit circle use the explicit residual `(1 − (c² + s²))·K`.

The ChatGPT draft `knowledge/reports/PAPER_E_CANDIDATES/2026-12-15-BRIDGE-OUTLET/BridgeOutletDraft.lean` is superseded:
- Its two definitions are included verbatim.
- `ew_bridge_outlet_pair` is re-proved as `cl104_step_pair` without the extra child argument.
- `ew_bridge_outlet_old_slot` is re-proved as `cl104_step_vs`.

No new axioms, no `sorry`, no `native_decide`.

## Derivation and countercheck

**Derivation.**
- Part A: `ff_foil_adjacent_actual_iterate` reduces the actual two-tick to `r240Powers q 2`. The compression follows from the cut formula on the chart.
- `β ≠ 0` follows from `β² = 16λ(1−λ)(1−2λ)² > 0`, using `0 < λ` and `4λ ≤ 1`.
- Part B: the outlet laws are obtained by pairing extensionality (`omegaHaarCompletion_pair_ext`) from the Gram table of the three buffer arms (`k`, `out`, `inlet`).
- The orbit, energy, Gram and reconstruction laws are inductions over `TreeN` using unitarity and the global inverse.
- The no-return law uses the adjoint of `L` and the arrows `L_true v₀ = w₀`, `L_true wᵢ = w_{i+1}`.

**Independent countercheck** (`countercheck.py`, `countercheck.log`: 2 358 checks, 0 failures). The script uses a finite model built only from the transport arrows, not from the Lean proofs:
- Exact sympy scalar identities for `P = 2, 3, 4, 5, 7, 11`, with the irrational `s = √(1 − c²)` kept exact.
- float64 vector identities (tol 1e-11) on a 164-dimensional model: `u`, a second `k`-bank mode `u₂`, and ladders of length 81.
- It covers: the chart compression and contrast, `F` orthogonal with global inverse, all transport arrows, orbits and tail energies up to `n = 25`, autocorrelations in both directions, the cut decay, no-return on random outgoing vectors (with `u₂`) over 30 steps, both counterexamples, the 53×53 integer Gram matrix, and the reconstruction with remainder `a^{2N}` and the Bernoulli bound.

This is a model check of the same abstraction, not a replay of the Ω operators.

**Mutation controls** (`controls.py`, `controls.log`): 11 single-statement mutations, all rejected. They are sign flips, a wrong slot, dropped energy loss, a shifted exponent, a removed hypothesis, a reversed bound, a dark incoming read, a commuting step and two Part A mutations. A rejection is a sensitivity control only, not a disproof of the mutated statement.

## Primary sources

- B. Sz.-Nagy, *Sur les contractions de l'espace de Hilbert*, Acta Sci. Math. (Szeged) 15 (1953), 87–92. Théorème I, p. 88: unitary dilation `Tⁿ = P Uⁿ|_H`. Théorème II, p. 91: continuous semigroups. The page and theorem references were confirmed by the owner/ChatGPT. Here the dilation identity `P_u Fⁿ P_u = aⁿ P_u` (rank-one `P_u`, equivalently `⟨u, Fⁿu⟩ = aⁿ`) and its minimality are proven natively for the scalar contraction `a`. The general theorem and its uniqueness are only cited and belong to follow-up (ii).
- Internal: ChatGPT research note `2026-12-15-BRIDGE-OUTLET` (REPORT.md, exact and spectral controls). The Claude review of that note (identities confirmed; "no free damping constant" overstated, because coupling, time unit and geometry are choices) applies unchanged. CL-104 makes the choice explicit as a supplied realization.

## Implementation and build evidence

- Sources: `CL104TwoTick.lean` (sha256 cffd8f79…2897, 28 declarations) and `CL104Outlet.lean` (sha256 0c63a0f8…6076, 106 declarations).
- `build.log`: isolated build on host worktree e245bdc (= claim base 719881b plus the reservation event only), Lean 4.35.0 eb6cafb. Both modules: exit 0, no warnings, no errors.
- `axioms.log`: full in-file dump including private declarations. 134 declarations: 114 `[propext, Quot.sound]`, 12 `[Quot.sound]`, 8 with no axioms. No `Classical.choice`, no `sorryAx`.
- `controls.log`: 11/11 mutations rejected.
- `countercheck.log`: 2 358/2 358 passed.
- Not run (within budget): full build, `lake check`, full export, comparison build.

## Result and remaining obligations

**Result.** The bridge outlet is realised natively, with these laws proven on the actual foil:
- the first step bound to the actual foil two-tick;
- a global inverse;
- an invariant outgoing span with exact no-return;
- an exact finite orbit and energy ledger;
- the necessity of the outgoing hypothesis (counterexample);
- integer-time orthonormality;
- `⟨u, Fᵐu⟩ = a^{|m|}`;
- minimality with an explicit approximation rate.

The CL-104 description items are covered except the classical limits.

**Open obligations (non-blocking follow-ups):**
1. CR-claude-c0b09b0dc6cc48bd9f9b6b7bc5d28d0d: classical comparison limits and the Poisson/Sz.-Nagy identification (Mathlib, Brotkasten).
2. CR-claude-19b74b6385ad4abd9a8eab8a10bd40df: primitive generability of `H₀`, `H₁` and `L`. Only the commutant obstruction is proven.
3. CR-claude-7656f2a1db9f4bba949462ae70741419: dynamical necessity of the outlet coupling (actual formation versus supplied dilation).

**Interpretation.** Any reading as a measurement or decoherence mechanism stays a hypothesis.

## Integration and paper placement

- Proposed native integration: `Phase3_0212.CL104TwoTick` and `Phase3_0212.CL104Outlet` (module rename `import CL104TwoTick` → `import Phase3_0212.CL104TwoTick`; bodies verbatim). This goes through the standard lakefile glob, exporter and migration route after ChatGPT's verification.
- Paper E, EW-RG6 (E-W2, E-W4, E-W5, E-W7, E-W8):
  - Part A goes under "compressed two-tick and final-read contrast".
  - Part B goes under "native outlet dilation", with the scope separation (i)/(ii)/(iii) stated in the text.
- Keep it distinct from the averaged phase factor of CL-107 (EW-PH2).
- The ChatGPT draft under `knowledge/reports/PAPER_E_CANDIDATES/2026-12-15-BRIDGE-OUTLET/` should not be integrated separately.
