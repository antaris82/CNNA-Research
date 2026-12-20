# CL-241: selected signed transfer and conditional return calculation

## Statement and scope

Claim `b8d9d2d054ac469cac6d2668cdad50e0`. Initial main `60bfaa4d393a6d334849b46ddb31b1630cb20296`; published claim/source baseline `e4ea603ea5497d0f396d3ee75af9b1afc19502b6`; Lean 4.35.0. On one actual completed Ω-energy carrier the parent turn sends a selected root-edge preparation to a strictly negative signed read, zero before the turn and with positive squared gain after it, at every positive selected depth. The actual adjacent child turn fixes the original entering unit edge. The affine first-row test has the exact equalization criterion in Lean, conditional on the stated scalar representation. With strictly increasing upper arity the qualifying lower pair is exactly 3,9. A resonant row and a nonzero alternating residual also give a conditional three-versus-six control. **The Lean proof does not identify that residual or the whole affine row model with the actual adjacent-turn orbit.**

## Reuse and dependencies

The exact draft closure appears in `support.tsv`. `EdgeTransfer.descendant/strict/every_depth/target_gain` give the actual signed entries. `RootLayer.outside_fixed`, `RootLayer.rebase_unit`, and `omega_not_inCone_child_parent` give fixation of the original entering edge. `StarSampling.arity_iff` and `StarSampling.three_period` identify the scalar resonances and recurrence. Searches in existing transport and native projection results found the individual raw edge entries and selected visible-mode compression, but not the complete adjacent-turn radial realization on this moving preparation. In the native inventory, Phase3_0087.RadialFlowTail already supplies the exact normalized radial tail via p3ckFlowTail, p3ck_tail_incoming, p3ck_tail_selected and p3ck_tail_energy; the candidate packages these properties together on the same carrier. Phase3_0079.SectorOverlap.p3cc_radial_nested_pair compares the unnormalized radial limits for one successor width, not the complete 2,3,9 Gram matrix. CL-239 identifies signed limiting half-discrepancies with fixed actual edge coordinates; it does not supply the radial realization.

## Derivation and countercheck

Proof authors: ChatGPT and Dot. ChatGPT provided the pinned Paper H draft chain and `transport/EdgeTransferDraft.lean`, `TRANSFER.md`, `FINITE.md` and exact arithmetic control at `8fd28ca336054c29e58442364dd0cd575352051b`. Dot combined the actual edge and positivity endpoints, gave the affine cancellation and strict arity filter, bound the native radial tail normalization, and separated the conditional three-step/six-step certificate from the actual radial realization. This is not an independent review decision.

For the conditional scalar result, if the off-diagonal row contrast is nonzero and the common prefactor is nonzero, equality of the two affine entries cancels the prefactor and common baseline, leaving zero slope. Native arity classification gives precisely the two one-star resonances; a strictly lower predecessor eliminates 2,3 as the lower pair. When the lower pair is 3,9, the conditioned row coefficient has period three. Testing at 0,3,6 isolates a residual that alternates with step parity. A nonzero residual distinguishes the intermediate read at three from the initial read, even when the row returns, and the control returns at six. This control only models the selected three sampling times and does not provide the actual full deeper trace.

Analytically, in `FINITE.md` the three radial profiles at one branch have exact Gram kernel 1/(max(k,l)−1), since at depth d precisely min(k,l)^d edges are common. The constant row and contrast plane behave differently: the plane is three-periodic at the resonance while the constant part changes its radial tail on odd steps. The first row returns, while the deeper test on the fresh branch reads 2/27 at three and zero at six in this model. Replayed `control.py` is the existing exact-rational Gram orthogonalization test (63 strict triples, 441 row samples); it recomputes projections from the analytical Gram rather than the recurrence, but does not check the identification of those projections with the completed Ω operators.

## Primary sources

P. R. Halmos, *Two Subspaces*, Trans. Amer. Math. Soc. 144 (1969), 381–389, [primary-original text, Theorem 2](https://paperzz.com/doc/8683378/two-subspaces). Checked the generic-position hypothesis and the complementary contraction form for two orthogonal projections over a Hilbert space. It explains the plane part of a product of reflections once the operators and compatible block are given; it neither identifies the radial profiles on the actual Ω carrier nor assigns any physical time to the turns.

## Implementation and build evidence

Direct imports: `EdgeTransferDraft`, `StarSamplingDraft`, and registered `Phase3_0087.RadialFlowTail`. Run with pinned Lean and Lake on PATH in the isolated claim checkout: `bash <candidate directory>/replay.txt`. It validates each support SHA-256, builds the registered dependencies, compiles all unsealed support and the candidate, runs `leanchecker -v SelectedEdgeReturn`, probes selected constants including private and generated auxiliaries, and runs the pinned rational control. The temporary meta code probes the environment only. See `build.log` and `axioms.log` for actual evidence.

## Result and remaining obligations

Partial. Actual single-turn transfer and entering-edge fixation are kernel-checked, as are the conditional arithmetic criterion and return control. The remaining part of CL-241 itself is the native realization of the radial block: use the existing normalized p3ckFlowTail profiles, identify their mixed-width Gram form and both restricted actual projections by Haar-block tests and completeness, then transport the exact 0/3/6 readings including the 2/27 deeper witness. A conditional scalar model or Python agreement is not a substitute. This was part of the original registered target, so no duplicate child obligation is created. Neither finite physical propagation nor an intrinsic chronology is derived.

## Integration and paper placement

Place under Paper H, transport, after the fixed-state signed-reading obstruction CL-239. The tree only indexes the selected edge families; the estimates and formal probes concern actual Ω Responses. Do not treat this partial attempt as an accepted candidate or add production imports before complete proof and independent review.
