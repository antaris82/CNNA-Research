# CL-160 | Lifetime of suppression in the native return channel

## Statement and scope

Lean 4.35.0, base 722043ebcf333fef55cb6112d194a92d09830afd. For every pin, admissible paired Ports, fixed native arity parameter b and full native state, let T be the specified return word of CL-159. It reverses the lateral transport on the first site, then applies the two forward CL-104 contacts. The fresh coordinate is the outgoing Y₁ read on the second site. Write a = cl104A b and β = cl104Beta b, so a>0, β≠0 and a²+β²=1. Use u for the bank coordinate and r for the X₁ coordinate. The active energy is E=u²+r². The other coordinates may have energy. Time n counts applications of T.

Under the clean input condition (the right slot and the entire right incoming ladder vanish initially), the following three properties are equivalent. Two consecutive fresh reads vanish somewhere on the forward orbit. All future fresh reads vanish. Initial active energy is zero. Eventual permanent silence is equivalent to the same criterion. For any strictly positive initial active energy, at least one read in every adjacent pair has strictly positive energy. Nevertheless every strictly positive fixed energy threshold eventually exceeds every subsequent signal. Total emitted energy converges to the initial active energy. No lower bound uniform in arity or translation to physical duration is assumed.

## Reuse and dependencies

The ten source dependencies in support.tsv are unchanged pinned research drafts by Dot and ChatGPT. The proof uses the existing definitions and theorems directly. In the following inventory, open means the catalogue obligation still awaits a completed workflow even where a Lean derivation exists.

| Source or existing obligation | Scope already available before this candidate |
| --- | --- |
| Phase3_0160.GenesisRecordFeedback, Phase3_0186.GenesisDRPBankNoDrain, Phase3_0189.GenesisDRPExclusiveRecord | Stored dual-mode silence, energy retention and permanent double records in their own models. |
| CL-134, NativeReserveSuppressionDraft | old_bank_no_feedback, single_then_both and coexist_forever already refute a general lock for the protected DRP round. |
| CL-140 and CL-162 | Cost of changing a separate region and the retained-component obstruction. A returned X₁ is an active component. Full retention of that component is not a premise here. |
| CL-159 and CL-160, loop/NativeClosedReturnDraft | round_pair, round_reads, direct_feedback, unit_dark_then_return, no_two_dark, clean_orbit and orbit_ledger. The prior no_persistent_dark is a statement about the active state at the start of the tested pair. |
| CL-160 and CL-162, loop/NativeRetentionFeedbackDraft | full_return_state identifies the whole concentrated state. component_no_edit gives the general orthogonal test. |
| CL-167–171, identity/NativePersistentRecordFeedbackDraft and NativeSourceRecordBirthDraft | Fixed older X₂,X₃,… reads, three-contact acquisition from empty output cuts, stable phase product with a dark read and a regenerated read, and equal-power sign controls. |
| CL-178, autonomy/NativeAutonomousSpliceDraft | no_common_step obstructs one pairing-preserving step matching the specified acquisition and return families. It does not exclude other implementations. |

The implementation does not duplicate those sources. The new conclusions control every late two-step window quantitatively, derive a limit using the actual recurrence, and compare identical **entire older-tail histories and total energies** with opposite answers to permanent silence. None of the linked obligations is administratively closed by this report.

## Derivation and countercheck

Correction following e0aa5219674949fc8dd393c7ae00f7e5. Proof contributors are ChatGPT and Dot. The earlier attempt 3e8e39e7cb4341e69a9536fbc319b1e3 incorrectly attributed the entire dependency chain to ChatGPT. Dot wrote ArmVacuumDraft.lean and TransportVacuumDraft.lean, the first two exact dependencies in support.tsv. These enter through NativeO6ConcurrentDraft and NativeO6SeamResponseDraft. See knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/DURATION.md line 17, O6.md section 5 and commit 99870cdfeba4de01b21923904fa01d4a37988678. ChatGPT contributed the other eight pinned drafts and the seven CL-160 modules. The mathematical files and support digests are unchanged from 97af2eb22f8747c642c64c283330e19fda537bbd. Only the replay pin, provenance and run evidence have been refreshed. The previous attempt remains immutable. See the collection's REPORT.md, EF_ENDPOINTS.md and EF_DRAFT_INDEX.tsv. The seven new modules use the original names and exact hashes. All calculations here are author-side evidence.

### From the two-step obstruction to a quantitative bound

Put d=au−βr and r′=βu+ar. On an empty right slot u′=ad and the next output amplitude is f₁=βd. A second empty slot gives f₂=β(a²d−βr′). TwoStepFloor proves directly, with no clean hypothesis beyond these two slots,

$$
2(f_1^2+f_2^2)=\beta^4 E+\beta^2(\beta r'-2a^2d)^2+
\beta^4(1+2a^2)d^2 .
$$

Also E′=a²E+β²r′². Thus positive active energy remains positive at every finite clean tick. The adjacent-pair disjunction is constructive. No choice of a first winning lane is made. The matched preparation βU+aX₁ concentrates into precisely X₁ and emits zero, then −β². ReturnBoundary.matched_run combines the earlier concentration with the ledger and the all-time result. The full prepared energy is one.

### Why the signal still becomes arbitrarily small

ReturnForm uses a derived quadratic comparison function

$$
G(u,r)=(1+a)u^2+a\beta ur+a(1+a)r^2.
$$

Substitution gives G(Tz)=aG(z) for the stated slot condition. A sum of squares gives aE≤2G, with a>0. This G is a proof device. The native pairing defines the conserved energy. ReturnDecay bounds E after 2n rounds using (a²)ⁿ and the fixed-arity limit from NativeOutletLimitDraft.fixed_tail_limit. Monotonicity then controls all later rounds. The proof of drains uses the project's TreeR.ConvergesTo for arbitrary initial active energy. The ledger yields total_emitted. The per-step debit yields below_threshold. Taking the threshold to zero first would lose this last implication.

For the previously known CL-170 source after three forward contacts, tuned_lifetime gives total emission tending to a⁴ with a nonzero stored phase product at every return tick. Its first fresh read vanishes. It is an explicit example satisfying the same lifetime theorem.

### Equal memory and energy, different future

Let Iⱼ be the first inlet ladder. The two sources before acquisition are

$$
z_{\rm quiet}=\beta U+a^2 I_0+I_2,
\qquad z_{\rm live}=\beta U+a^2 I_0+I_1 .
$$

Both output regions start empty and both sources have equal total energy. Apply the same three first-site contacts, then T repeatedly. The extra delayed pulse in the quiet case reaches X₀, which is fixed under T. For the live source that unit is in the active sector. Both older tails start with X₂=a, X₃=β² and vanish at later slots. Their common product aβ² is strictly positive. SameRecord.same_tail proves equality at every old slot and every tick. The total energy agrees for the entire return as well.

Quiet has zero initial active energy and all fresh reads vanish. Live has initial active energy one. It emits in every pair of rounds and its cumulative emission tends to one. RecordDecision.no_history_decision rules out **any** predicate of the stated joint history that decides eventual permanent silence even on these two inputs. The history includes total energy and all older X coordinates, including future values. It excludes X₀, X₁, the bank, the input timing and the competing output. The theorem is not a claim that identical full vectors have different futures. It also does not identify a fresh nonzero coordinate with a second macroscopic click.

## Primary sources

At the pinned base, see PHASE_III/Phase3_0212/CL104TwoTick.lean (coefficient and power definitions, cl104_beta_sq, cl104_beta_sq_pos), CL104Outlet.lean (cl104_step_pair and propagation on inlet and outlet ladders), Foundation/Completions/TreeAnalysis/CompletenessScope.lean (ConvergesTo) and the original loop and identity files indexed above. The exact support files are listed in support.tsv. No external empirical input or literature priority claim enters these deductions.

## Implementation and build evidence

Run python3 replay.py CHECKOUT FRESH_OUTPUT from this directory on a clean checkout of the specified base. Lean 4.35.0, targeted Lake build (1124 jobs), warning-as-error compilation, leanchecker of all seventeen modules including prerequisites, the 1226-constant axiom census and all 62 candidate theorem probes passed. Only propext and Quot.sound are allowed. The driver validates the existing #print axioms output in two unmodified support modules. See build.log and axioms.log. Initial elaboration timeouts in the lifetime and decision proofs were removed by separating the first output and the predicate comparison into lemmas. No production-wide build was run.

Run python3 controls.py for a separate finite rational comparison with u=βx. The script uses β² directly, compares the closed recurrence with the sum-of-squares inequality and G, and propagates two unit signs in the source comparison. It passed 3483 two-step windows and 86 source pairs across 16 return rounds, as recorded in controls.log. This calculation tests the reduced recurrence and slot convention. It does not replace the carrier-level proof or validate the experimental interpretation.

## Result and remaining obligations

Candidate for the existing CL-160 target. The quantitative statement is for the same native transport with the specified empty right input. The supplied preparation order is an additional model choice. CL-178 already addresses the simplest proposed autonomous splice. The existing CR-chatgpt-7349bcdbebf749bcb6b381b922867ff5 distinguishes observable darkening from a macroscopic detector veto. The contrast interaction of its parent is a different dynamics. The nonblocking follow-up studies how a pulse already emitted propagates, its field comparison, and transverse multiplicity. It is not a premise of any claim here.

## Integration and paper placement

Paper E, alongside CL-159–162 and the fixed-label examples of CL-167–170. Paper F can reference the observation-window distinction. Before production integration, independently adopt the exact pinned prerequisites or justify their replacements, register each shared module once, and bind the actual release revision, new source names and declaration anchors. The present candidate neither changes production imports nor releases a paper.
