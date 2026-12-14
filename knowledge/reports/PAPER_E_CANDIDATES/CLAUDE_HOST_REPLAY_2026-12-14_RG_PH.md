# Claude host replay and countercheck of the Paper E staged drafts EW-RG1–7 and EW-PH1–4

Evidence only. Drafts unmodified, not sealed, not registered as candidates; no reservation. Reviewer: Claude. Host: Lean 4.35.0, worktree at main 2f4b8246da371969f20aa9f02520fc8e5fe119e3; PR #17 head 6ce5dc0da57587ab8a3354871b657cf23f7f68da for the feeder draft.

## Kernel replay

`lake build +Phase3_0202.FoilMultiChannelSpectrum +Phase3_0203.FoilSiblingChartEnergy +Phase3_0200.FoilRegionalNative +Phase3_0203.FoilThermalTurn +Phase3_0201.FoilR249RotationPowers +Phase3_0201.FoilProtectedFeeder +Phase3_0201.FoilProtectedOverlap +Phase3_0200.FoilNativeFlow`: 1139 jobs, exit 0. Then `lake env lean` on an unmodified temporary copy of each draft:

| Draft (sha256 prefix) | Tasks | exit | errors / warnings | `#print axioms` |
|---|---|---|---|---|
| `2026-12-14-RG/RecordResidualDraft.lean` (197fb4bb76264248) | CL-99–101 | 0 | 0 / 0 | 4× [propext, Quot.sound]; `ff_ew_no_equivariant_fixed_selector` none |
| `2026-12-14-RG-COMPLEMENT/RecordComplementDraft.lean` (cb8ad97407ea2e18) | CL-102–105 | 0 | 0 / 0 | `ff_ew_remove_read_zero`, `_balanced` [Quot.sound]; other 4 [propext, Quot.sound] |
| `2026-12-14-PHASE-RECORD/PhaseCorrelationDraft.lean` (46b0ffa4d2f6ec75) | CL-106–108 | 0 | 0 / 0 | 7× [propext, Quot.sound] |
| `2026-12-14-PHASE-FEEDER/ProtectedPhaseReadDraft.lean` (95897cc763134e17, PR #17) | CL-109 (proposed) | 0 | 0 / 0 | 2× [propext, Quot.sound] |

All 20 staged endpoints elaborate as written, so the reports' "unbuilt, possible elaboration issues" caveat is resolved for these files. `decide +kernel` occurs only for `polyCheck` certificates; no `native_decide`, no `sorry`.

## Mathematical countercheck (independent derivation)

- **RG1 (CL-99):** with `ff_mc_sibling_compression_row` the residual `P(f_j − P²·row_j) = Σ f` is exactly `P(I − S) = J`, `S = I − J/P`; `S` acts as 1 on the sum-zero part and as `1 − r/P` on the collective vector, so `(1 − r/P)^n → e^{−rt}` for `n/P → t`. Gram `(P I − J)/(P − 1)` of r sibling directions has eigenvalues `P/(P−1)` and `(P−r)/(P−1)`, positive iff `r < P`. Correct. `_constant`, `_zero_sum`, `_no_single_coordinate` are direct corollaries; `ff_ew_no_equivariant_fixed_selector` is a generic Bool lemma (no Ω content), correctly scoped in the report as a comparison tool.
- **RG4 (CL-102):** `A' = A − A_j v_j` has `A'_j = 0`, stays balanced and is orthogonal to `v_j` (kernel-checked); the pairing conversion factor `((p−1)/p)/((p−2)/(p−1)) = (p−1)²/(p(p−2))` is right.
- **RG5 (CL-103):** nonzero spectrum of `(p−1)/p Σ_{j∈K}|v_j⟩⟨v_j|` equals that of `(p I − J)/p` on `d = |K|` labels: 1 (multiplicity d−1) and `(p−d)/p`; `‖w_K‖² = rd/(p−1)`, reads `−r/(p−1)` and `d/(p−1)`, normalized weights `r/(pd)` and `d/(pr)`, total omitted `r/p`. Correct; the report's warning that collective rank one gives no exclusive label for `d > 1` is accurate.
- **RG6 (CL-104):** double tick `cos = 1 − 8λ(1−λ)`, `p²(1 − a) → 8`, `a^{⌊tp²⌋} → e^{−8t}`, and `C U⁴ C − (C U² C)² = −b²` on the visible line. Correct.
- **RG7 (CL-105):** the `1/(4N)` approximation scan argument and the margin `(p−2)/(2p)` for `p ≥ 3` are correct; `p = 2` tie correctly excluded.
- **PH1 (CL-106):** `det C₂ = AB|u₁ − u₂|²/4` derived as `AB(1 − |1+w|²/4) = AB|1−w|²/4`; the full common-phase quadrature mean has rank two. Correct.
- **PH2 (CL-107):** `|F_N| = |sin(Nδ/2)/(N sin(δ/2))|`; with `P²δ → r` the three window regimes and the `r = 2, t = 1` minor eigenvalue `(1 − sin 1)/2` follow. The rank discontinuity statement (finite rank two vs. limit rank one) is consistent with finite monotonicity.
- **PH3 (CL-108):** `v₁ = αe₊ + βe₋` with `αβ = √(1−g²)/2`; mirror read difference `4abxy` (kernel-checked); E-W6 ensembles: equal second moments `I/2`, fourth product moment 0 vs `144/625`. Correct.
- **PH4 (proposed CL-109):** packet reads `x ± y` and total energy `x² + y²` are kernel-checked on the binary site (`g.arity = 0`). Trace `τ = 4(P−1)/P³ − 2 ∈ (−2, −1]`, `−3/2` at `P = 2`, never an integer; with `τ = a/b` reduced, `U_k = b^k T_k ≡ a^k (mod b)` excludes `T_k ∈ {0, 2}` for `k ≥ 1`, so `x_n² = y_n²` (which forces `u^{8n} = 1`) never occurs from the axis. Exclusive-limit bound `sin²(4na − π/4) ≤ 4a²` for the nearest `n`. Correct.

Independent numeric/exact control (own code, not the staged `exact_control.py` scripts): RG5 spectra, norms and weight ledgers for p = 2..8 and all omitted sets; PH1 determinant on 500 random complex inputs; PH4 exact Chebyshev recurrence for P = 2..60, k = 1..159 (never 0 or 2) and the limit bound for P = 10..10⁴: 11426 checks, 0 failures.

## Limits

Compile checks of drafts, not sealed candidates: no MANIFEST, no negative controls, no isolated `lean -o`. The report-level analytic statements (spectra, window limits, trace recurrence, positive-budget extraction) are not yet in Lean; the drafts prove only the listed algebraic endpoints. Physical readings (record, event, Born weights, RG) remain hypotheses, as the reports state.

## Addendum: closure drafts of 916b8f4 (`2026-12-14-RG-PH-CLOSURE/`)

Host Lean 4.35.0 at main 916b8f4; `lake build +Phase3_0203.FoilSiblingChartEnergy +Phase3_0203.FoilThermalTurn +Phase3_0200.FoilDecisionTransfer +Foundation.RealListSums +TreeAnalysis.ApartnessStrength +Phase3_0200.FoilNativeFlow +RESEARCH_R240_ROTATION_ORDERS.R240_RotationOrders`: 1112 jobs, exit 0. Unmodified temporary copies, `lake env lean`:

| Draft (sha256 prefix) | exit | errors / warnings | `#print axioms` |
|---|---|---|---|
| `GramRankClosureDraft.lean` (328b9814fa57ac08) | 0 | 0 / 0 | 7× [propext, Quot.sound], 1× [Quot.sound] |
| `PositiveBudgetDraft.lean` (5ed8986a4cb1bb86) | 0 | 0 / 4 (deprecated `if_pos`/`if_neg`; use `ite_eq_left`/`ite_eq_right`) | 2× [propext, Quot.sound], 2× [Quot.sound] |
| `TraceArithmeticDraft.lean` (fa9d79014e1ec35e) | 0 | 0 / 0 | 4× [propext, Quot.sound], 7× [propext] |
| `PhaseCorrelationClosureDraft.lean` (3cf1e6fa72a3a288) | **1** | **1** / 0 | det polynomial [propext, Quot.sound]; `ff_ew_feeder_total_energy_poly` **[sorryAx, Quot.sound]** |

The one error is a name clash: in `ff_ew_feeder_total_energy_poly` the parameter `h : F` is shadowed by `have h : polyCheck … = true`, so `lookup [x,y,h]` receives the proof. Renaming the `have` to `hc` (and the final argument) compiles with exit 0 and both theorems [propext, Quot.sound]; the fix is supplied as a patch, the staged file is left unchanged. `by_cases` in `ffEWFirstAbove` uses the decidable QStar order (no `Classical.choice` in the axiom profile).

Countercheck: even witness `au + dv = 1 − s³ + s³`, odd witness `a·u₀ + P·v₀ = 1` and the cube lift `(1−t)(1+t+t²) + t³ = 1` (kernel-checked as polynomials); the mirror obstruction `x² = y²`, `x² + y² = 1` ⇒ `(2x)² = 2` ⇒ `U² = 2d^{2n}` divisible by d, contradicting the squared Bézout identity, is correct and avoids the eighth-power route. `ff_ew_trace_mirror_exclusion` is conditional (unit of the power, trace embedding, Bézout and nonunit d as hypotheses), as the report states. Positive-budget extraction via `lt_cotrans` is constructive and Prop-valued, as stated. Own exact control: Bézout witnesses for P = 2..2000 (both parities, d ≥ 2, `a/d = τ`) and `U_k² ≢ 0 (mod d)` for k = 1..39: 80959 checks, 0 failures.

## Addendum 2: joint CL-109/105/101 drafts of 5d983a6 (`2026-12-14-JOINT-LIMIT-LOGIC/`)

Host Lean 4.35.0 at main 5d983a6; `lake build +Phase3_0200.FoilNativeFlow +Phase3_0203.FoilThermalTurn +Phase3_0200.FoilDecisionTransfer`: 1107 jobs, exit 0. Unmodified copies:

| Draft (sha256 prefix) | exit | errors / warnings | `#print axioms` |
|---|---|---|---|
| `JointClockDraft.lean` (294aff08bf3563d8) | 0 | 0 / 0 | 5× [propext, Quot.sound], `ffEWJointClock` [Quot.sound] |
| `JointLimitLogicDraft.lean` (002b1c882d686a1b) | 0 | 0 / 0 | 8× [propext, Quot.sound], 3× [Quot.sound] |
| `2026-12-14-RG-PH-CLOSURE/PhaseCorrelationClosureDraft.lean` after ChatGPT's shadowing fix (3a8d9ebc44805695) | 0 | 0 / 0 | 2× [propext, Quot.sound] (no `sorryAx`) |

Countercheck of the joint report (own code): rotating `(1, ξ)` to `−π/4 + ε` gives `E_L = (sin ε + ξ cos ε)²`, `E_R = (cos ε − ξ sin ε)²`, sum `1 + ξ²`; the rational double-tick recurrence `X' = cX − DY`, `Y' = X + cY` with `y = −√D·Y` and invariant `X² + DY² = 1` is right (`c = 1 − 8λ(1−λ) = cos 4a`). Exact rational search for p = 2..400: the first crossing `X² < DY²` occurs within p double ticks for every p (for p = 2, 3 the first tick already overshoots and the axis state itself is the pre-crossing state), `0 < ε ≤ 4a`, `0 < w_L(0) ≤ D ≤ 16/p²`, both finite energies positive for ξ ∈ {0, 2⁻¹⁰, 1/8, 1/4, 1/2}, `|w_L^(p) − w_L^∞| ≤ 4/p` from the angle term, and `w_L ≤ 9/20` for p ≥ 16: 5117 checks, 0 failures.

Scope finding (proportional, not a defect of the drafts as staged): the Lean logic chain in `JointLimitLogicDraft.lean` is the existing native calibration `ff_foil_tap_zero_*` / `ff_foil_tap_no_finite_dark_certificate` (FoilDecisionTransfer) specialised to the stream family `x = ½·markovReal s`, `y = 0`, at tap step 0; the "right" record is the tap of `x = 1`. It does not yet connect these taps to the limit of the rotated feeder energies `E_L^(p)` at the rational clock: that the limit of the finite feeder reads equals `ξ_∞²` (and of `E_R^(p)` equals 1) is analytic only. `JointClockDraft.lean` defines the rational clock and proves the norm invariant, but no Lean theorem yet states that `ffEWJointClock` returns `some` or bounds the residual angle. These two bindings are the substantive remaining obligations of CL-109/101 in this joint route.
