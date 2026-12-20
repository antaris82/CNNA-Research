# CL-140 | Exact cost of suppressing an orthogonal register

## Statement and scope

Lean 4.35.0 at 3d4b90ce50c1d92abf57bebf090bfe51c4f357d5. In the native completed Haar energy space at any pin, let O be the old cut and P the competing cut. Require P O = 0. Write E for the squared norm, B for the real pairing and Q for the complement of P. Fix an unmarked reference x with O x = 0 and prescribe any surviving old component m with O m = m. Set b = E(P x), c = E(Q x), X = E(x) = b+c. For any native real k between zero and one, the desired target energy is at most (1−k)² b. The parameter k is the requested fractional amplitude reduction. It is not a dynamical gain or a probability.

PriceTest defines CanReduce by existence of a component y orthogonal to x with O y = m, E(y) ≤ E(m)+ε and the required suppression in x+y. In CNNA.PaperFMemoryCost.budget_iff, when c is strictly positive, this is equivalent to

$$ k^2 b X \le c\,\varepsilon . $$

The minimum is attainable in this output space even with m specified. The necessity direction also holds at c=0. With c=0 and b>0, no strictly positive k works at any budget (no_outside). These results characterize instantaneous additive edits. An actual trajectory has the same necessary bound under the stated hypotheses. Attainability by a fixed update rule requires additional evidence.

## Reuse and dependencies

The existing CL-140 draft NativeMemoryCostDraft.lean is adopted byte for byte. It imports Phase3_0185.GenesisDRPReadyCapacity, Phase3_0185.GenesisDRPMetastability and Phase3_0201.FoilProtectedOverlap. It already proves full_cost for complete erasure, a weaker partial_cost without orthogonality, register_threshold_survives, and autonomous_lock for the opposite register for every subsequent protected round. No sharp partial result or attainment was claimed by that draft. The full cost for k=1 agrees with ff_drp_complete_depletion_energy applied to the unretained edit. We retain the weaker estimate because it requires less.

The prior inventory matters. Phase3_0160.GenesisRecordFeedback handles stored modes on the dual carrier. Phase3_0186.GenesisDRPBankNoDrain and Phase3_0189.GenesisDRPExclusiveRecord address old packets and simultaneous entries. The CL-134 draft NativeReserveSuppressionDraft already has old_bank_no_feedback and coexist_forever. CL-162 treats a fully retained component, and CL-159 actually returns one mode. The later no-veto candidate CR-chatgpt-3ae2248293c14b90a8aacfdb6b87ecfa estimates distance to passive memory. None of those statements supplies this optimal partial-edit budget with a prescribed residual mark.

## Derivation and countercheck

Sole proof contributor ChatGPT. The original source is knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeMemoryCostDraft.lean archived at 787a63622f4aa3d77fc100022eed3864adac1792, the ChatGPT E/F staging collection. SharpCost, AttainCost and PriceTest are new ChatGPT proofs. No independent review is claimed.

Let z be the part of y outside O. Then B(x,z)=0 and P z=P y. With α=B(P x,P z), Cauchy–Schwarz and the requested output bound give α ≤ −kb. Nonnegativity of E(P z+k P x) gives E(P z) ≥ k²b, without dividing by b. Orthogonal balance gives B(Q x,Q z)=−α, hence c E(Q z) ≥ k² b². Adding yields sharp_loss. The mark budget follows by native Pythagoras. This controls the energy missing from the old region of the separately transported edit. The energy of the whole system can remain constant.

For c>0 choose t with tc=kb and put y=m−kP x+tQ x. Self-adjointness gives the reverse cut separation. The two overlap terms cancel, O y=m and P(x+y)=(1−k)P x. The cost is exactly k²b+t²c. This proves attain_cost and the reverse implication of budget_iff. The cases k=0, b=0 and complete extinction are included. For example, b=c=1 and k=1/2 require a loss of 1/2 for final target energy 1/4. Full extinction costs 2. At c=0 the compensating direction is absent. If the transported components are correlated or the interaction changes with the input, the sharp bound need not apply.

## Primary sources

At the pinned base see PHASE_III/Phase3_0185/GenesisDRPReadyCapacity.lean lines 36–86, ff_drp_complete_depletion_cross through ff_drp_complete_depletion_energy, the native reservoir identity ff_drp_reservoir_orthogonal_cross_balance, ConsolidatedR61.HaarCauchySchwarz and ConsolidatedR67.HaarCompletenessSandwich (r67C_le_of_sq_le). The original target and limits are in ACCESS.md and EF_ENDPOINTS.md in the staging directory above. These are intrinsic mathematical comparisons. No external empirical result or priority claim is used.

## Implementation and build evidence

Run python3 replay.py CHECKOUT FRESH_OUTPUT from the sealed directory on a clean checkout at the stated base. The targeted Lake build, lean -j1 -DwarningAsError=true and leanchecker for each of the four modules passed. The full isolated declaration census examined 176 constants. All 27 public theorem probes passed with only propext and Quot.sound allowed. See build.log and axioms.log for exact commands, hashes and output. No full production build is asserted.

## Result and remaining obligations

Candidate for the existing CL-140 target with sharp attainment in the stated class. transported_bound applies to any common additive pairing-preserving transport with a blank old cut on the reference. It does not construct an interaction that spends the required budget. CL-159 and CL-160 already track real return and regeneration. CL-167 through CL-170 track joint labels with active modes. The existing nonlinear comparison is outside the additive theorem. No new task or claim of physical exclusivity is needed.

## Integration and paper placement

Paper E, cost of feedback, with cross-reference to the Paper F phase and count distinction. Integrate the adopted draft once, then SharpCost and AttainCost, followed by PriceTest. Register the actual released revision, anchors and imported prerequisites upon independently accepted integration. This isolated submission makes no change to the production graph or paper status.
