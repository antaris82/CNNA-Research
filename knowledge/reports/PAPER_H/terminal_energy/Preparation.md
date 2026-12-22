# Native source preparation: conditional certificate, usable output, and a restriction obstruction

## Statement and scope

Task CR-chatgpt-03c95fa560124b98bd1ca98438c00f83, published claim b0df0eb6937d478e849dec1f757517e5, reservation base 4d5c3f68c912aa726094521cb64f10abf39e5e00 and baseline 1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9. Tested canonical source revision c56a57cb2c7340ded29bef8c3f899813a51c3967. The parent has since received additive native integration (migration 0021): the test imports its now-registered interfaces, which were not present at those paths on the reservation base. This is a partial attempt on the unchanged claim baseline.

Indices, coordinates and states use native TreeN, TreeR QStar, OmegaHaarNamedEnergyCompletion p, MemoryLaw.drive, PairedRadiation.atOut and OrbitShift.partialTrain. Given p : OmegaNode TreeN.zero, c : Ports, b : TreeN, t : TreeR QStar with (1+a*a)*t=1 for a=cl104A b, and either weak : Bool, the admitted source class is initial-bank membership in MovingFrame.member p c b t weak TreeN.zero x, i.e. the native frame of the bank and spare mode (not a quantized particle count). Let r=a*a, M_d=MemoryGeometry.ray p c b t d, L_x(n,i)=atOut(p,c,drive^n(x),i). The early preparation predicate is L_x(1,0)=L_{M_d}(1,0) of both real port amplitudes. Define residual Y_x=x-partialTrain(d,m) in the initial representation; the subtracted component back-transports the actual accumulated emitted train. The scalar norm is the energy pairing. Time here is a native step index.

For every admitted source, the early read equals the designated ray read iff the source is that ray. The early read shifts to depth k at step k+1, so it remains available along the unmodified drive. Removing the accumulated prefix has exact squared residual energy (cl104Pow r m)^2, positive at every finite m, and later actual output amplitudes are unchanged, including the next nonzero fresh pulse. The restriction cannot itself be inferred from that finite history.

## Reuse and dependencies

Parent CR-chatgpt-20b40093dcff4705ad7fac080905bf1d, exact accepted candidate 4c79af4b39b2434494fb3b742d9b298e, digest e1cc50e0a1ba833d7863747da8728942cdebc3761f8d9e39ffa929409e2abcb4, receipt knowledge/integrations/4c79af4b39b2434494fb3b742d9b298e.json. Parent awaits independent receipt verification; this attempt does not verify its integration. Preparation.lean imports only Phase3_0255.CR20b40093PrefixRadius and Phase3_0255.CR20b40093RealAnalyzer. dependencies.tsv enumerates 1,252 matched native transitive source hashes and used .olean hashes. Context: P61, P63, P176, CL-126, CL-160, CL-176, CL-213, CL-244, MI1/MI2; no closure claimed.

- PHASE_III/Phase3_0254/CR53d36368MovingFrame.lean: MovingFrame.member, MovingFrame.embed, MovingFrame.stream, MovingFrame.fresh specify actual frame, shift and fresh read. Membership is a native frame-coordinate existence statement, not an observational predicate.
- PHASE_III/Phase3_0254/CR53d36368OrbitShift.lean: OrbitShift.partialTrain, OrbitShift.tail_energy identify exact squared distance of ray and back-transported finite output train, (cl104Pow r m)^2.
- PHASE_III/Phase3_0253/CR5901637bMemoryLaw.lean: reversible normalized drive and exact linearity. PHASE_III/Phase3_0253/CR5901637bBankPath.lean: BankPath.second_read_ne yields distinguishable ray states.
- PHASE_III/Phase3_0255/CR20b40093BlindPrefix.lean: BlindPrefix.first_injective on initial frame; shifted; pulse_asymmetry; ray_counterpart constructs a delayed native edit preserving earlier full reads and all intensities while differing at a subsequent pulse.
- PHASE_III/Phase3_0255/CR20b40093PrefixRadius.lean: center_known, center_early, center_late, radius, diameter_bound, sharp; finite prefix energy and ambiguity already proved.
- PHASE_III/Phase3_0255/CR20b40093BlindCircular.lean: BlindCircular.twin_sources gives normalized delayed circular twins with identical prior views and distinct later handed responses.
- PHASE_III/Phase3_0255/CR20b40093RealAnalyzer.lean: RealAnalyzer.real_criterion establishes conditional later real delayed analyzer separation iff z.2 * det u v is nonzero for unit phase z and the specified packet windows.

Duplicate search used the parent's report and these integrated native definitions and theorem statements. The individual native shift, injectivity, and radius estimates are not new discoveries; the explicit prior preparation/use theorem and exclusion of delayed counterexamples from the specified source class are additions.

## Derivation and countercheck

New source authored by ChatGPT (including a ChatGPT worker in the same actor role). The already integrated parent theorems are used through their published native imports, not copied from Dot or Claude drafts. The parent records ChatGPT and Dot as substantive proof contributors to its earlier candidate; this is retained as dependency provenance. No unpublished proof by another actor incorporated. No separate independent AI review of this result.

13 public endpoints in namespace CNNA.SourcePreparation:

| Endpoint | Mathematical result |
| --- | --- |
| recognized_iff | Bank source restriction, first full amplitude equality iff source ray. |
| distinct_reads | Ray reads distinct under the normalizer equation. |
| protected_read | First read transported to age k along unmodified drive; not irreversible protection. |
| residual_read, residual_early, residual_late | Linearity + causal support of actual back-transported prefix give zero old modes and exact unchanged later readings. |
| residual_energy, residual_positive | Exact remaining squared norm and strict positivity for every finite prefix. |
| next_usable | Next actual fresh output equals that of the ray and is nonzero. |
| exact_prefix_removal | For any norm-one state with full prefix reads equal to ray, exact same residual energy; early reads removed and later reads unchanged. |
| admitted_excludes_delayed_edit | At every nonempty finite prefix there exists a norm-one jointly generated alternative outside initial bank, matching all prior full reads and all intensities but differing at next read. |
| recognized_with_use | Admitted source + prior certificate yield persistent early read and quantitative usable residual for arbitrary finite prefix. |
| delayed_circular_excluded | Identical-prior delayed circular twins cannot both have both real components in the admitted initial bank. |

Decisive limitation: bank membership is an external admission hypothesis for this theorem, not an early-read conclusion. PrefixRadius.radius leaves a sphere of squared radius (cl104Pow r m)^2 > 0, with diameter squared bound 4 times this and sharp attainment already proved by the parent. The new delayed-edit obstruction applies even with all intensities for each m>=1. The delayed-circular obstruction applies the actual control in the product of two real native energy spaces. For m=0 residual is entire ray. For positive finite m its norm remains positive and decreases geometrically under derived 0<r<1. Later amplitudes have exactly zero error under the specified algebraic separation of a prefix, not under arbitrary physical measurement. The previously proved RealAnalyzer.real_criterion is compatible: it needs coherent delayed observations and nonvanishing z.2*det u v, not a future sample before it exists. z.2=0 and singular row pairs are exact degeneracies. No new empirical/numerical validation.

## Primary sources

Primary mathematical evidence is the precise canonical Lean source revision above. The accepted parent's REPORT.md records the previously consulted sources: Ihar Lobach, Statistical Properties of Undulator Radiation, Classical and Quantum Effects (2021), §4.3, pp. 84–87, figs. 4.4–4.5, https://knowledge.uchicago.edu/record/3591/files/Lobach_uchicago_0330D_16080.pdf?ln=en#page=97; Aleksandr Romanov et al., Experimental 3-dimensional tracking of the dynamics of a single electron in the Fermilab Integrable Optics Test Accelerator (IOTA) (2021), §§5.1–5.3, pp. 9–11, https://lss.fnal.gov/archive/2020/pub/fermilab-pub-20-652-ad.pdf. These are context for preparing a system before further use, not proof premises. Originals not independently reread for this run; no new empirical or novelty claim. A physical single-electron or one-event count does not follow.

## Implementation and build evidence

Lean 4.35.0, x86_64 Linux, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Tested canonical root c56a57cb...; prior targeted integration build cache from /workspace/scratch/cd3d878179aa/full-ten at HEAD 6822b4ec632a452c58ad07266394e6607650f249. source_check.py recursively follows project imports, verifies identical source bytes for all 1,252 reached modules and presence of their .oleans, records exact SHA-256 values for both in dependencies.tsv. Run successfully with canonical root and cache root; dependencies.log. This is a reused source-matched cache, not a new from-scratch native build. No source modified in either checkout.

For reproduction with a matching built canonical environment (Lean 4.35.0; supply actual binary and built module paths):

    export PATH=/path/to/lean-4.35.0-linux/bin:$PATH
    export LEAN_PATH="$PWD:/path/to/canonical/.lake/build/lib/lean"
    lean -j1 -DwarningAsError=true -o Preparation.olean Preparation.lean
    leanchecker -v Preparation

build.log: exact targeted compile exit 0. axioms.log: all 13 public theorem endpoints only [propext, Quot.sound], no sorryAx, Classical.choice or native_decide. checker.log: actual leanchecker -v Preparation exit 0. Earlier development attempts had an incorrect rewrite direction and a nonexistent TreeN.succ_le_succ name, fixed before final clean build. One leanchecker attempt lacked Lean on PATH and passed after setting it. No full lake build, lake check, fresh full export, role-independent verification or kernel claim for the historical reservation imports. Local objects excluded from delivery.

## Result and remaining obligations

Partial, not candidate_ready for full obligation. The restricted source class and early preparation/read-use test are mathematically explicit and kernel-checked using the canonical additive parent source; exact remaining norm and next usable pulse proved. Remaining substantive gaps: (1) derive or physically justify which source histories are admitted from autonomous Ω dynamics rather than assume initial bank membership; (2) implement an irreversible or operationally protected readable preparation record and its interaction with the usable output, rather than shift-persistent read and algebraic separation; (3) derive individual event/count semantics, if possible; (4) derive actual analyzer law and phase-reference conditions for intended physical preparation rather than assume analyzer rows/model. Prior identification cannot be generalized to arbitrary joint states because the formal delayed counterexamples exclude it. Gaps remain within the active change; no new child IDs created, no parent, candidate or paper release state closed. Related CR-chatgpt-a5c104e423a74698a99626ad60b5581f (choice of law and preparation), CL-213 (autonomous selection), MI1/MI2 remain independent.

Next: use native source preparation interaction with an explicit readout ledger; prove admissible outputs enter initial-frame class or justified weaker class; compose with native protected-register read and its energy budget. Challenge via causal delayed twins and RealAnalyzer phase/row degeneracies. If source restriction cannot be derived, retain conditional theorem and formal obstruction without physical single-excitation preparation claim.

## Integration and paper placement

This module remains outside registered libraries; no change to lakefile.toml, registered source, exporter, registry or paper release. Suitable as partial mathematical research in Paper H native source/relational motion thread and cross-reference Paper E pre-detection and registration distinction. If independently approved later, exact native statements (with admission and normalizer hypotheses) can be registered as narrow additions by additive migration, scoped new-constant export, receipts and catalogue anchors. Preparation/particle interpretation is conditional and open; no proof state closure or peer review asserted.
