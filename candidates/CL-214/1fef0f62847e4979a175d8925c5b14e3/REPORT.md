# CL-214 | What survives a completed write?

## Statement and scope

Base 44a7da6a4edc9c33ba4aa8aa8af963449d87f808, Lean 4.35.0. At any pin p and binary site g (internal arity zero), compare the complete writer W, its two resolved factors and repeated protected rounds. At the comparison layer test ordered aggregation for finite nonnegative mass partitions, including zero bins. An outcome rule is separate from changing the physical register vector.

## Reuse and dependencies

CL-104 and CL-109 provide context for the source and detector. CL-115, CL-120 and CL-123 motivate the support and trace distinctions. The native import Phase3_0184.GenesisDRPProtectedBridge supplies ffDRPWriteRegisters, ff_drp_exact_register_write, ff_drp_protected_iterate, ff_drp_forever_fixed_energy, ff_drp_norm_two_swap_selfadjoint and ff_drp_writer_isometry. The writer consists of two swaps between source and register packets at index zero. The protected round also advances the records. The private reg_swap_involutive concerns individual swaps. WriterRecurrence derives recurrence of the joint operator from commutation and pairing preservation, then tests arbitrary persistent predicates and monotone clocks. The G556 pairing separates vectors. A search of the DRP sources and the Paper H order drafts found the native two-factor calculation and the analytical selector argument, but no combined verified classification in these representations.

## Derivation and countercheck

Sole proof contributor ChatGPT, including the original EventOrderDraft.lean copied unchanged from knowledge/reports/PAPER_H/order at this base, introduced in 95d4fbe5a3ce4848c95b3a5da02c3a9d4366c42e. The catalogue explicitly attributes that draft to ChatGPT. The three extensions are new ChatGPT work, drawing on the same actor's EVENT.md. This report and replay provide no independent vote.

* In EventOrderDraft the two writing directions are orthogonal. The swaps commute on every input. An untouched cut cannot see the other factor. For the input bank [a+d,a−d] the resolved reads are (2a²,0) or (0,2d²). Both serializations finish with (2a²,2d²), unchanged in all positive protected rounds. In particular with a=d=1 the first label is unrecoverable from the common endpoint. Reversing the factors is a counterchoice about the observable, not an assertion of physical interchangeability.
* In WriterRecurrence the adjoint reverses the word. Commutation restores it, so isometry gives W²=I. Thus every W-persistent proposition is invariant and every globally nondecreasing TreeN reading is flat on each W-orbit. Applying W twice to the initially dark bank restores darkness. These results concern W alone. The protected round is a different map.
* CumulativeCut uses nondecreasing finite cumulative meshes of native reals from zero to one. Coherence demands the same binary answer at equal cumulative boundaries, precisely the comparison by merging everything on each side. The three-bin mesh proves monotonicity of the binary rule. Conversely a normalized monotone Boolean cut determines the first crossing by a finite scan. Equal endpoints cannot win. Strict positivity requires witnessed strict separation across every jump, proved as an equivalence. There is no construction of an exact test on arbitrary real names.
* OrderedMemory uses n positive unit atoms mapped monotonically to bin labels. Missing labels have zero mass. Applying a merger to the identity list classifies every sound commuting rule by its rank at each n. Repetition of atoms tests changes of denominator. Fresh restart on every containing block forces first or last, as does dependence only on support. Irrevocable prefix choice forces first. The counterexample at the interior rank fails restart. These restart tests are formalized for rational refinements. They are additional hypotheses, not native transitions.
* With M positive and rank m running from 0 to M−1, the selected atom is floor(m n/M). In a prefix of c atoms the count is ceil(c M/n). Subtraction gives absolute interval discrepancy below one. Repeating one fixed rule on identical balanced inputs instead gives discrepancy k in 2k trials. A traversal of ranks has been supplied in the counting experiment.

## Primary sources

Original definitions and arguments at the base above, PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean (registers 33–53, swaps 221–277, protected iteration 439–463, pairing 793–853), Interfaces/LocalGlobalBridge/Rootless_Global/G556HaarCompletionProjectionGeometry.lean (pair_ext) and knowledge/reports/PAPER_H/order/EVENT.md (2026, two writes and ordered records). These are direct local mathematical results. No external empirical law or priority claim is used.

## Implementation and build evidence

From the sealed directory run python3 replay.py CHECKOUT FRESH_OUTPUT with a clean checkout at the stated base. The driver invokes targeted lake build, lean -j1 -DwarningAsError=true, leanchecker -v per isolated module, Lean.collectAxioms on all constants and #print axioms on public endpoints. See build.log and axioms.log for exact successful commands and hashes. The native build cache is reused. No full production build is asserted. An initial unsealed cumulative mesh proof used a tactic that brought in Classical.choice, rejected by the declaration census. The submitted version passes the restricted census.

## Result and remaining obligations

Candidate solution of the specified writer and decision tests. The arbitrary mesh result is conditional on a supplied selector or cut. The exact restart and count models use finite integer units and positive integer denominators. Selection from a summary neither suppresses the competitor nor supplies the required trial schedule. Nonblocking child CR-chatgpt-56640a52a9cd412787f4334c28c6f63f tests the actual advancing memory and its temporal interpretation.

## Integration and paper placement

Paper H, construction order, with the detector counterexample in E. Keep the comparison rules distinct from the native writer. Proposed ordering EventOrderDraft then WriterRecurrence, with independent OrderedMemory and CumulativeCut. On independent acceptance bind the names and proof catalogue to the actual production graph and revalidate the released source. No integration, paper release, physical clock or single-outcome law is claimed.
