# Dot's phase, read schedule and open O6 drafts

The first four source files are unsealed research drafts by Dot. The fifth, CL-180, is a new unsealed draft by ChatGPT. The following English review notes combine Dot's two archive reports with independent checks and two follow-up specifications by ChatGPT. A local replay establishes the draft statements on the tested imports. Admission still requires a reservation, adoption against the then current sources, a scoped build with the prescribed evidence, sealing, independent review, integration and the paper review process. Keep the external test material out of native imports.

| CL | Home for the result | Source and consumer boundary |
|---|---|---|
| 172 | F, sampling | [PhaseFluxDraft.lean](PhaseFluxDraft.lean) uses E's register pair and D2’s adjacent step. Cite the resulting finite identity when comparing sampling rules. |
| 173 | E, read protocols | [ReadScheduleDraft.lean](ReadScheduleDraft.lean) gives F the energy difference and the two schedules as a counterexample to monotone suppression. |
| 174 | D2, O6 endpoint | [O6OpenVacuumDraft.lean](O6OpenVacuumDraft.lean) applies the generic D2 outlet (P144) to the same bank vector. E can cite its survival formula. |
| 175 | D2, conditional balance | [O6TemperatureDraft.lean](O6TemperatureDraft.lean) consumes the CL-104 amplitude and the limiting O6 gap. Refer to the coherence condition wherever a population update is used. |
| [179](#cl-179) | F, finite budget | Decide the positive reference increment hypothesis for fresh disjoint output energy. |
| [180](#cl-180) | D2, two gaps | [O6TwoGapReturnDraft.lean](O6TwoGapReturnDraft.lean) tests one unchanged return protocol supplied by E. |

For a local citation give the input, normalization, output formula and scope in the consuming paper. Point to the home theorem and its equation when numbered. The identifiers here are stable search keys pending typesetting. E supplies the ordered chart, base cut, feeder, preparation and concrete return word. D2 supplies the generic CL-104 outlet (P144) and O6 levels. F supplies the sampling question. Reuse the Foundation pairing, norm and projection results by reference throughout. No second construction is needed for the interface between papers.

## CL-172

In `LocalStar.Rootless.EFBridge`, `actualRegisterImbalance` evaluates CL-109 on an arity-zero feeder site. For arbitrary chart coordinates the false cut minus the true cut is
`Y = E_L − E_R = ((x+y)²−(x−y)²)/2 = 2xy`.
The site hypothesis and orientation matter. For a unit step `q=(c,s)`, put `X=x²−y²` and `T=cX+sY`. The update is `T' = T−2sY`. On a unit input `T²+(cY−sX)²=1`. For powers of q from (1,0) the draft proves

    2s Σ_{j<N} m_j Y_j = m_0 T_0 − m_N T_N + Σ_{j<N}(m_{j+1}−m_j) T_{j+1}.

Use `weightedPhaseFlux_telescope` for arbitrary supplied masses and `actualPhaseFlux_telescope` for the unweighted specialization on the single adjacent step ffFoilAdjacentCoord b=(c,s). CL-173 and CL-179 use the doubled step (a,β). The convention in EF_Born_and_Time is E_R−E_L=−Y. Reverse the sign before combining the two readings. The weighted statement is on coordinates. The register interpretation follows by pointwise substitution of the separate feeder theorem. The endpoint mass cancels against the last difference. No division is used, including at s=0.

**Analytical extension to verify in Lean.** Subtract prefixes with unit masses. On any window of this orbit, the absolute value of `4s Σ(E_L−1/2)` is at most 2. Thus the bias in the *sum* is at most `1/(2|s|)` for s apart from zero. Keep the division-free bound in the native target. A geometric sampling model or a rational counter needs its own justification. Arbitrary masses may even be signed.

**Reuse boundary.** [QuadraticEnergyDraft](../../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/QuadraticEnergyDraft.lean) already contains the normalized register contrast. Reuse it where applicable. CL-127 and CL-128 address counter traces, CL-129 and CL-130 a selected outlet weighting. The new contribution is the exact finite boundary and mass-variation term. CL-109's `c109_axis_fed_records_both_lit` is a control against reading an energy pair as exclusive events.

## CL-173

Work on one adjacent chart with `V=(a,β)` the CL-104 two-tick rotation and C the base cut. Both runs begin with C. In `LocalStar.Rootless.EFBridge`, `actualReadScheduleFactors` and `actualEnergyScheduleFactors` compare the squared chart read and the actual Haar energy, respectively. The retained amplitudes are `(a²−β²)x` and `a²x`. Combining the energy theorem with `nativeUnitScheduleFactor` gives

    E(CV²C z) − E((CVC)² z) = β²(β²−2a²)x² = β²(1−3a²)x².

**Analytical extension to verify in Lean.** For arity P≥2, `a=1−8λ(1−λ)` and `λ=(P−1)/P³`. For P=2,3 we get 1/8 and 329/729 respectively, giving `3a²<1`. For P≥4,

    3P³−64(P−1) = (P−4)(3P²+12P−16) ≥ 0.

Then λ≤3/64, so a≥329/512 by monotonicity on [0,1/2], giving `3a²>1`. With β² positive the energy difference is positive for P=2,3 and negative for P≥4 when x²>0. For x=0 both vanish. CL-104 already compares the *amplitudes*. The sign change concerns the squared observable. The extra projection intervenes in the evolution. It supplies no rule for autonomous event generation or distant suppression.

## CL-174

`LocalStar.Rootless.bank_is_o6_first` relabels the output of g by k distinct from its inlet. Its first outgoing vector is definitionally `cl104U p g k`. For r≥0 and window length j+1, `bank_o6_vacuum` gives zero under lowering and eigenvalue r under the symmetric tapered energy. Now also require k distinct from the original output. Apply the **original** site's `ewBridgeOutletStep`. The nonzero coefficient at its first advanced output rules out every scalar multiple of the bank (`bank_not_stationary_ray`). At iteration n the bank cut retains squared norm `(a^n)²` (`bank_vacuum_survival`).

CL-143 tests lateral transport, CL-144 treats seam and age reads. Here the identification links two different operations on one vector. Reuse CL-104's `cl104_cut_orbit_u` and the existing source-cut calculation. The conclusion concerns an endpoint and coherent export. It does not characterize a global ground state, thermal equilibrium or tunnelling.

## CL-175

In `LocalStar.Rootless.O6TemperatureDraft`, the bank on `x u + y v₀` reads `ax−βy`. This is a specialization of the CL-104 single contact also used in CL-148. Reversing y preserves the two input squares. The bank square for −y minus that for y equals `4aβxy`, and their exact arithmetic mean equals `a²x²+β²y²`. A nonzero cross term excludes a single-valued population update from those input squares. CL-136 and CL-149 treat related sign tests for other observations. Here the issue is the transition from amplitudes to populations on the bank.

* If the input population h is supplied at each step and coherence is removed, `weightsUpdate(p,h)=a²p+β²h` has the unique fixed point h. The multiplier on differences is a². Different h give different fixed points with the same damping. The draft proves the algebra without supplying a stochastic process or a mechanism to discard phase.
* `adjacent_balance_geometric` assumes down≠0, up=down·q and balance at every adjacent pair. The conclusion is `p_j=q^j p₀`. Positivity, summability, normalization and a common physical dynamics require further evidence.
* `thermometer_gap` reuses CL-143's `ff_o6_vac_arm_step` for the limiting fixed arm, with gap 2r. A strictly positive test gap needs r>0. Finite tapered levels do not have this common gap in general.

The selected Haar-cylinder Gibbs calculation (CL-88/P06), height restrictions (CL-25), and incompatible common weights (CL-30) apply to their own carriers and dynamics. None supplies the missing rates. No KMS condition, physical temperature or time calibration follows from this update.

## CL-179

**19 December 2026.** The [finite budget argument](budget/README.md) and its [native draft](budget/FiniteReferenceBudgetDraft.lean) continue the earlier [reference increment proposal](../../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/EF_Born_and_Time.md). For fixed arity and fixed positive gain the sum of positive reference increments over 2N increments of the two-tick orbit (4N adjacent ticks) is at least N a²β⁴ before multiplication by the gain. This also applies to a nonnegative majorant of the signed increment. It excludes payment at every tick from the clean CL-159 return’s finite fresh-output budget. Re-reading a stored phase is outside this expenditure assumption. Adoption and review remain pending.

## CL-180

**New native draft.** Use [CL-159 round](../../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/loop/NativeClosedReturnDraft.lean) unchanged on valid CL-148 ports. Write T for the round, B for the Haar pairing and e_j for the second site's outgoing age j. Fix r>0. On this one arm the two limiting gaps from age 0 to ages 1 and 2 are 2r and 4r. Define the finite probes on **the same** two-round window

    u_k = Σ_{n=1,2} B(e_k,T^n e_0)²,     d_k = Σ_{n=1,2} B(e_0,T^n e_k)²,     k=1,2.

Test positivity of all four weights before checking `u₂ d₁² = d₂ u₁²`, necessary for `q(2Δ)=q(Δ)²` if the ratios represent positive Boltzmann factors. A missing reverse channel is a meaningful negative answer. Multiplication through zero denominators would give a vacuous equality.

**Checked draft result.** In `CNNA.O6TwoGapReturn`, `gaps` instantiates the limiting-level formula. CL-159's `right_slot` and `right_inlet` pull the reverse observations back to inlet ages 0 and 1, orthogonal to the outgoing arm. From `round_reads` on e₀ and the right-arm shift (CL-148 `retained` with the first-site inverse fixing the second arm), the first-round age-one amplitude equals a and the second-round age-two amplitude equals a. The second-round age-one amplitude equals −aβ². Thus `forward_weights` gives u₁=a²(1+β⁴) and u₂=a². Both are positive. `reverse_zero` gives d₁=d₂=0. The theorem `test` rules out each equation u₁=d₁t and u₂=d₂t² for every scalar t. In addition, for inputs `x U ± y e₀`, U the bank, the first-round fresh amplitudes are `aβx ± ay`. The square for +y minus the square for −y is `4a²βxy`, carried to age 2 at round two. For x=1 and y=β, `opposite_signs` gives equal input squares while the age-two square is zero for −β and nonzero for +β. CL-159 gives a feedback word, CL-175 an abstract balance law. This test connects the same two gaps to one specific word. Finite transition weights are distinct from stationary rates. Failure for this second arm leaves protocols with a returning second inlet open.

## Provenance and replay

Dot supplied two archives. The four original Lean sources and both sets of external inspection texts, exact control programs and axiom tables were preserved byte for byte. The new CL-180 draft and return checks are separate. `phase` and `thermal` in [replay](replay) identify the corresponding archive artifacts. The original reports are indexed by digest. This dossier records their mathematical content in English.

| Group | Archive, base revision | SHA-256 of archive and of original REPORT.md |
|---|---|---|
| phase | `CNNA-Paper-E-F-Lean-Kandidaten-20261218.zip`, `32f661b10b09285307b82e534d4237c694f96b2b` | `fc1d6b2f3f69292f54d3cb9370e53cf005131131c2848fcfe371963e77d048c7`, `093fa5d6f3bdf9e54a7100d58616927c9265622d98caf372c77850acfd4479b5` |
| thermal | `CNNA-O6-Temperatur-Kandidaten.zip`, `fcfa0ab7754f898dc3fe22afba1829be82636fbe` | `03b13534841eb018d60dd9f48b96b6a6afadc66f8b76d5ce7c55436fdf30b4c1`, `93ba057302a8a56fabbd01aaef56f16dc8bf60d68afd4c58a331e2c9239da542` |

The four original source files were absent from the main snapshot `fcfa0ab` and the PR #65 snapshot `5aa41e1`. The thermal archive also includes [ArmVacuumDraft](../../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/ArmVacuumDraft.lean), identical to the existing CL-143 source at PR #65. Keep that copy as the only dependency. Target-level overlaps are described above. No general equivalence claim rests on a filename comparison.

Tested on the PR #65 tree with prebuilt native dependencies. The 1,123 recursively resolved repository import sources had the same bytes as on `fcfa0ab`. The [recorded result](replay/status.json) binds their ordered manifest digest, source digests, direct imports, compiler version, axiom distributions and control output. It does not certify rebuilding those dependencies from scratch.

| File | Theorems | All declarations | Lean 4.35.0 and leanchecker |
|---|---:|---:|---|
| PhaseFluxDraft | 7 | 49 | pass |
| ReadScheduleDraft | 4 | 24 | pass |
| O6OpenVacuumDraft | 4 | 35 | pass |
| O6TemperatureDraft | 9 | 57 | pass |
| O6TwoGapReturnDraft (ChatGPT) | 10 | 63 | pass |
| ArmVacuumDraft (shared) | 20 | 54 | pass |

The external checks reproduced [73 phase rows](replay/phase.tsv) and [146 thermal rows](replay/thermal.tsv), including internal declarations. The additional [525 return rows](replay/return.tsv) cover the new 63 declarations and 462 in the five reused CL-159 dependencies above ArmVacuumDraft. Every reported axiom set is contained in `{propext, Quot.sound}`. The temporary inspection programs import Lean outside the draft graph. No native file imports a test program or Mathlib. Dot's exact controls cover 5,934 finite phase states, 46 schedules, 1,215 population updates, 10,935 iterations, 162 sign checks and 1,134 balance checks. The additional [control program](replay/return_controls.py) tests CL-179 and CL-180 by rational arithmetic on arities 2–64, with 1,512 increments, 756 paired bounds and 315 two-round preparations. Finite tests complement the draft proofs.

To reproduce from the repository root with the pinned toolchain and Python 3.11 or later, use a checkout containing both this directory and the shared PR #65 dependencies through CL-159.

```sh
lake build +Phase3_0212.C109Trace +Phase3_0212.CL104TwoTick \
  +Phase3_0204.FoilO6EnergyTransportBoundary +Phase3_0212.CL104Outlet \
  +TreeAnalysis.ApproxClosure +Rootless_Global.G495HaarGlobalDirichlet \
  +Rootless_Global.G0j46RealZeroEnergyRigidity \
  +Phase3_0204.FoilO6BilateralEnergyObstruction +Phase3_0205.FoilO6EnergyPhaseBlindness \
  +Phase3_0212.C109Feeder +Phase3_0212.C109Clock +Phase3_0212.CL106Covariance \
  +Rootless_Global.G673HaarIntrinsicComplexForm +Foundation.RealListSums \
  +Rootless_Global.G0j34StrongGradientEnergyConvergence
D=knowledge/reports/EF_D2_BRIDGE/2026-12-19
out=$(mktemp -d)
lake env python3 -B "$D/replay/replay.py" "$out/run"
cmp "$D/replay/status.json" "$out/run/status.json"
```

The exact comparison includes the platform string. On another architecture compare the version, manifest, sources, declaration sets and control results separately. The temporary directory contains the full import-source manifest and logs for inspection.
