# Paper F: relative phase, sampling and the identity of a count

Research supplement to Paper F (Response identity), with a dependency on Paper E (actual exclusive event formation). Source baseline: CNNA-Research main 228c5019da4e2711b0665bb49dc6905cb844377e. Unsealed ChatGPT staging, pending adoption and independent review. A local targeted Lean replay of the corrected drafts has now passed, as documented below. No paper release, physical selection, new source law or independent random trials are asserted.

## What is already established

- CL-51 and the detector-effect modules give positive, complete branch weights with a residual branch. `p59_three_positive_branches_fixture` has three simultaneously positive branch energies. An energy assignment with sum one is not an exclusive event.
- The calibrated DRP gives register energies proportional to squared amplitudes. `ff_drp_two_calibrated_rates_unique` identifies rates under positivity, quadratic dependence and the stated calibration. It does not derive a detector-to-counter transition. The fixed rational odd-grid run (CL-91) gives an exact single count per prescribed step and exact period counts. The proposed CL-120 branch at `c74e042` binds fixed rational weights by a conjunction; its external seed, transition and physical interface are still open. No duplicate of that target is proposed here.
- CL-109 gives `w = (x+y)^2/2` and `1-w = (x-y)^2/2` on the unit chart. From the axis, both record energies are strictly positive at every finite read. The angle-to-energy relation and the prescribed feed are actual native constructions; an exclusive event identity is not part of them.
- CL-57 proves uniform deterministic tick means for its specified rotations and continuous observables, with persistent correlations. CL-95 and CL-104 provide slow phase advance and outlet energy decay, respectively, in their separate constructions.

## Candidate statements

| Proposed obligation in this change | Draft | Claim and remaining checks |
| --- | --- | --- |
| CL-127 (native) | [VariableGridDraft.lean](VariableGridDraft.lean) | Lift the **existing** `ff_ew_grid_step` to an arbitrary finite list of prescribed numerator inputs sharing one mesh and initial interior complementary residue. Record the entire count trace; each entry is either (1,0) or (0,1), and the cumulative sum is the number of inputs. This differs from the constant-increment run of CL-91 and from a single serial shared-residue scan (proposed CL-124). |
| CL-128 (comparison) | [BinaryPhaseCounterDraft.lean](BinaryPhaseCounterDraft.lean) | Binary-arity CL-109 coordinate model with multiplier `(-3+i sqrt(7))/4`. Identify the protected register weights in this chart, derive exclusion of integer prefix totals at seeds 1/4 or 3/4, and derive one count per step in the floor-ledger comparison. The adapter evaluates the actual native axis orbit and CL-109 feeder. The accompanying native drafts give the orthogonal register split and the quadratic read after a sibling writer. The floor rule and its seeds remain inputs of the comparison. |
| CL-129 (comparison) | [SamplingMomentDraft.lean](SamplingMomentDraft.lean) | Exact finite second-harmonic energy ledger with unspent source energy. The native draft derives each sampling mass from the orthogonal CL-104 tail increment. Matching these increments to CL-95 phases defines a comparison sampling protocol. The joint generator and its read schedule remain open. |

### Native energy and the effect on a competing read

Write $B$ for the native Haar pairing and $E(X)=B(X,X)$ for the energy. `omegaHaarCompletion_pair_self` (G550) identifies this equality, and `omegaHaarCompletion_energy_scale` (G554) gives $E(cX)=c^2 E(X)$. `omegaHaarCompletion_residual_decompose`, `omegaHaarCompletion_reminimize_residual_pair_zero` and `omegaHaarCompletion_reminimize_pythagoras` (G555) give the native orthogonal split at a cut. [QuadraticEnergyDraft.lean](QuadraticEnergyDraft.lean) applies these statements at two actual readouts.

1. **CL-109 protected registers.** `ff_foil_adjacent_chart_pair`, `ff_foil_feeder_isometry` and `ff_foil_record_rounds_pair` give the isometry of the fed chart. `c109_feeder_stored` and `ff_drp_fixed_register_reads` give the vector identity $X=P_LX+P_RX$. Pairing extensionality identifies $P_RX$ with the left cut's exact residual. Pythagoras gives $E(X)=E(P_LX)+E(P_RX)$, and `c109_feeder_register_energies` identifies the individual summands as $(x+y)^2/2$ and $(x-y)^2/2$. For $x^2+y^2=1$ the left and right energies are $1/2+xy$ and $1/2-xy$. `observed_exact` from `FoilFlowBridge` evaluates the actual axis orbit at binary arity, giving the weight used by the floor comparison. The existing `c109_axis_fed_records_both_lit` gives coexistence at every finite read of that orbit.
2. **CL-104 outlet.** `cl104_orbit_u` and `cl104_cut_orbit_u` give $F^n u=a^n u+T_n$ and identify $T_n$ as the exact source-cut residual. The native tail recursion adds $e_n=\beta a^n v_1$ to the transported old tail $F T_n$. `cl104_tail_out`, `cl104_out_step`, the lateral adjoint and the backward arrow $v_1\mapsto v_0$ give $B(e_n,F T_n)=0$. Step isometry then gives $E(T_{n+1})=E(T_n)+E(e_n)$ with $E(e_n)=(\beta a^n)^2$. The finite sum is $1-a^{2N}$ and the remaining source energy is $a^{2N}$. The evaluated amplitude $a=1-8\lambda(1-\lambda)$, with $\lambda=(P-1)/P^3$, gives $0<a<1$ for $P\ge2$. Every finite increment is strictly positive in this initialized outlet trajectory. At $P=2$ the first two increments are $63/64$ and $63/4096$, with $1/4096$ still in the source after the second. These are resolved energy transfers in the same outlet trajectory.

[SequentialEnergyDraft.lean](SequentialEnergyDraft.lean) follows the actual sibling writer via `ff_drp_sibling_record_orbit` and `ff_drp_sibling_fixed_record`. The written component was read along the unit mode $w$. For a second mode $v$ orthogonal to the old record bin, the new read coefficient is

$$
B(v,X_{\mathrm{after}})=u-d,\qquad u=B(v,X),\quad d=B(w,X) B(v,w).
$$

Its squared coefficient is $(u-d)^2$, so the energy difference in the normalized mode is $d^2-2ud$. For the actual writer, the register geometry cancels the old-bin term when the same mode reads again. That mode stays dark, consistent with `ff_drp_sibling_no_later_write`. An orthogonal inlet retains its amplitude and energy. The squared read can even increase when the removed part had interfered destructively. For example, in the real two-coordinate algebra let $w=(1,0)$, $v=(3/5,4/5)$ and $X=(4/5,-3/5)$. Then $u=0$ and $u-d=-12/25$. This is an algebraic control on the formula. Existence of an actual second detector at that read direction is a separate dynamical claim.

There is a conditional route to exclusion of a second release. `ff_drp_autonomous_train_release_budget` in `GenesisDRPMetastability` requires a reserve release of at least $q$ to have $q^2\le 4M E_{\mathrm{train}}$, under its stated bounds on the reserve with and without the train. If only a train with $E_{\mathrm{train}}\le a^{2N}$ can reach a second detector after CL-104 tick $N$, then $q^2>4M a^{2N}$ rules out that release. `release_below_threshold_of_remaining_source` composes those statements. Deriving that routing bound, a read threshold and the time of a first stable event in one common system remains open. The source-cut bound by itself is compatible with several nonzero transfers.

### Binary clock countertest

The exact orbit in rational coordinates is `(x,y) -> ((-3x-7y)/4,(x-3y)/4)`, interpreted as `x+i sqrt(7)y`. The prefix mass is `N/2+sqrt(7)b_N` with rational `b_N`. Adding 1/4 or 3/4 never gives an integer: if `b_N != 0` it is irrational, otherwise the fractional part is 1/4 or 3/4. Hence the left/right floor totals sum to N under complementarity. Each is monotone because each increment lies in [0,1]. Their step differences therefore sum to one and are individually nonnegative. At seed 1/2 the first weight 1/2 produces (1,1) under parallel floor counting. The native source for the protected register energies is `c109_feeder_register_energies`; finite coexistence is `c109_axis_fed_records_both_lit`. Therefore the **count labels** in the comparison and the **positive register energies** in the native model have different joint histories. A physical map between them is an open requirement.

### Outlet-weighted second harmonic

For a unit phase $z$, the left effect is $w=(1+\operatorname{Im} z^2)/2$. For masses $m_j$ and phases $z_j$ up to tick $N$, put $M=\sum_j m_j$ and $J_2=\sum_j m_j z_j^2$. The register sums are $(M+\operatorname{Im}J_2)/2$ and $(M-\operatorname{Im}J_2)/2$. Their total plus the unspent energy is one for the CL-104 ledger. In the equal-tick, whole-circle average the second harmonic vanishes. CL-57 proves equal-tick means for its specified rotations and observations.

For the explicit comparison assign one doubled CL-95 tick per CL-104 outlet step and set $z_j=z^j$ with initial phase zero. The arities must agree. For two sibling modes with CL-95 index $n$, pair them with the CL-104 chart `path (n+2)` so both have $P=n+4$. By the native ledger the masses are $(1-s)s^j$ with $s=a^2$. The infinite geometric second moment is $(1-s)/(1-sz^2)$ when $0\le s<1$. Under the slow-clock rates $P^2(1-s)\to16$ and $P^2\delta\to4$ in positive orientation, the moment tends to $16/(16-8i)$ and the left energy mean tends to $7/10$. Reversing orientation conjugates the moment. The limit concerns energy-weighted sampling. A count frequency requires a further detector-to-event map.

`c104_common_first_read` and `c104_next_read_gap` in `CR7656Necessity.lean` show that the native rotating two-tick read and the CL-104 outlet read already differ at the second step by $\beta^2$. The common tick convention supplies an external comparison protocol. The exact gap rules out identifying the two read traces through that convention.

## Earlier staging validation and registration

`controls.py` independently checks the finite counter, orthogonal energy splits and CL-104 budget using exact arithmetic. It also checks numerical convergence of the weighted moment. Native/comparison claims, port identity, reset choice and physical event formation remain separate. Do not mark the drafts candidate_ready. The canonical author delta is staged for review with this handoff. The next eligible author should reserve the appropriate obligation, adopt the draft, run the exact pinned targeted build and axiom checks, and seal the candidate under the standard protocol. The older proposed CL-120 and CL-124 IDs are cited only as branch proposals where not present in the replayed catalogue.

## 2026-12-18 follow-up: local kernel evidence and handoff for independent review

The previous stage was b17b9d542c35fbc89c035da53dc1caa162f574a0. All five pre-existing draft files have been repaired without changing their theorem statements. The new [ReferenceIncrementDraft](ReferenceIncrementDraft.lean) adds the actual CL-104 / CL-109 midpoint identity `reference_increment_from_registers`: the endpoint change of the second squared coordinate equals the signed product of the CL-104 transfer coefficient and the actual difference of the two CL-109 register energies at the intermediate tick. This is native algebra. It does not derive the detector's choice of sampling times.

The local toolchain is Lean 4.35.0, with the official release archive checksum independently matched and all nine Git dependency pins checked. See [versions](local_replay/versions.json) and [source hashes and counts](local_replay/status.json).

| Draft | Theorems (including private helpers) | Named declarations | Axiom ceiling |
|---|---:|---:|---|
| VariableGridDraft | 1 | 4 | propext, Quot.sound |
| SequentialEnergyDraft | 7 | 7 | propext, Quot.sound |
| QuadraticEnergyDraft | 16 | 18 | propext, Quot.sound |
| ReferenceIncrementDraft | 6 | 6 | propext, Quot.sound |
| BinaryPhaseCounterDraft | 12 | 21 | propext, Quot.sound, Classical.choice |
| SamplingMomentDraft | 24 | 31 | propext, Quot.sound, Classical.choice |

The exact draft bytes passed Lean elaboration/kernel checking, named declaration axiom queries and module replay with leanchecker. A second run reproduced all six .olean files and axiom logs byte-for-byte, using the same installed compiler and built dependencies. The new reference module also passed leanchecker --fresh, including replay of imported constants. [Evidence directory](local_replay/) contains the Axiom and replay logs, source and compiled-file hashes and the check driver. The complete raw logs and repeatable original patch are preserved in CNNA_PaperF_Lean435_Pruefung_b17b9d5.zip (Library file libfile_971990e355288191b7568c6ab4c54341). The raw full source dependencies were checked by targeted builds (1139 native jobs, 4233 bridge jobs including cached dependencies). This is author-side local evidence. It is not a Claude review, sealed candidate, integrated host claim or paper release.

The new [E/F analytical discussion](EF_Born_and_Time.md) and its [arithmetic controls](ef_time_controls.py) distinguish the proposed flux-weighted clock, the symmetry-based rate law, competing clock schedules and counterexamples. These statements beyond the existing Lean drafts are analytical or conditional. In particular CL-129's combined asymptotic limit is still an explicit analytical comparison, not a fully discharged Lean obligation. Do not equate long-time rates with exclusive single-packet measurements.

### Handoff to the regular review workflow

- CL-127: VariableGridDraft.
- CL-128: BinaryPhaseCounterDraft.
- CL-129: SamplingMomentDraft and the new ReferenceIncrementDraft as a native supporting result.
- QuadraticEnergyDraft and SequentialEnergyDraft are supporting native lemmas. Match their exact statements against the existing E/F obligations before adoption; do not close or duplicate an obligation on the basis of thematic overlap.

These obligations are proposed in this PR's catalogue deltas, not assumed registered on main. Reconcile the current main and catalogue chain before publication. Once an eligible author has reserved an available obligation, the author may adopt the verified draft bytes and re-run the required evidence checks in the isolated claim directory. Claude may carry out the independent check of a Dot-authored sealed candidate, or independently inspect this draft immediately. If Claude adopts and seals it as author, the verifier must be ChatGPT under the current integration protocol. No author self-verifies. No status is advanced here.
