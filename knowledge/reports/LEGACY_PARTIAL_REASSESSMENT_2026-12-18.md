# Partial legacy changes — closure-readiness audit

Exact input main `08a0986fe17a2970ef0a631a52af972eb95b5418`, 2026-12-18. Eight legacy changes were examined against their original UR12 descriptions, current source, canonical module inventory and retained evidence. This review does not certify superseded evidence absent from the slim repository. No new Lean kernel replay.

| Change | Disposition | Remaining requirement |
|---|---|---|
| CL-01 | Nine exact HOST_0206 export-bound anchors independently reconstructed; matching Claude candidate now submitted. | Archive evidence independently verified; integrate candidate metadata without overwriting historical records. |
| CL-02 | Current renamed module inventory consistent (four mappings below). | Archival registry hashes and migration evidence independently confirmed; integrate recovery candidate then disposition. |
| CL-03 | Citation rule restated in the current repository below, with exact declarations and scope. Ready for independent review, not self-closure. | Claude checks rule and independent verification; paper selection remains separate. Optional source docstring not required and is not changed. |
| CL-04 | Current six productive names and paths consistent (below). | Archival registry hashes and migration evidence independently confirmed; integrate recovery candidate then disposition. |
| CL-08 | Current four new module names, namespace convention and source match; original owner choice (a) is recorded in UR12. | Full archive map now independently checked by dependency-token equality and bijectivity, not term equality; integrate recovery candidate then disposition. |
| CL-14 | Ongoing coverage process; current coverage quantified below. | Semantic classification and verified coverage of the remaining modules. Not close-ready. |
| CL-17 | Retained HOST_0206 and additive migrations anchor current inventory, not the original historical merge receipt. | Recovered original REGISTRATION_DELTA.tsv and registry chain independently confirmed; integrate recovery candidate then disposition. CL-10 and release validation remain separate. |
| CL-18 | Ledger exists and is being populated. | Check remaining relevant original sources before novelty claims; link and scope results. Not close-ready. |

## CL-03 — binding citation rule

The four abstract `LocalStar.Rootless.r221_signed_*` theorems (negPair involution, split-minus graph, split conjugation and plus-to-minus implication) in `PHASE_III/Phase3_0197/R221SignedSplitP55Plane.lean:12–52` quantify over the supplied `SignedResponseIso V D`. The latter is defined at `GlobalOmega/FreeResponse/Rootless_Global/G107AbstractResponseDualAlgebra.lean:13` with inverse maps and compatible negatives as explicit assumptions. Cite only as conditional results. In the actual represented instance `omegaRepresentedResponseSignedIso` (`GlobalOmega/FreeResponse/Rootless_Global/G198RepresentedDualAlgebra.lean:118`), `toDual x = ⟨x⟩` and `fromDual d = d.source`; the represented response wrapper is not an identification with the full continuous dual or an inverse DtN theorem. Do not silently substitute either interpretation. No uniqueness claim about all future instances.

The five concrete `LocalStar.Rootless.r221_P55_*` endpoints at lines 54–101 concern the specified P55 binary/ternary witness plane, with its fixed normalization. They establish the exact complex/split square identities, coordinate injectivity under the stated equality, failure of the sector commutant condition and the specific generator-energy identity. Cite as concrete native endpoints in the retained HOST_0206 evidence. None of the four abstract or five concrete statements closes the six historical open bridges.

CL-01 metadata: exact source SHA-256 `2c3023e1f384d41ea0d92219cf2b9ded2f258d8f3d4946e67b4d6994e3fed951`; both compressed and uncompressed host export digests match BASELINE.json. All nine declaration names, source ranges, statements and type/value hashes were independently reconstructed. The actual catalogue delta for these anchors is intentionally left to the archival recovery candidate integration, to avoid duplicate anchors. No source change, disposition change or release.

## Current name bindings (not a recovered historical migration manifest)

| Changes | Historical name | Current registered name | SHA-256 |
|---|---|---|---|
| CL-02 / CL-08 | `Phase3_0174.GenesisHaarRelaxationTest` | `Phase3_0174.GenesisHaarNonRelaxation` | `41b1a2394ee5c33c1f8cb8c88eb1c1f4c37dba1f5ddb181c8b0b3de1759dfbce` |
| CL-02 / CL-08 | `Phase3_0180.GenesisPrimitivePhaseProbeFixed` | `Phase3_0180.GenesisPrimitivePhasePartnerReadout` | `7c7727173e497a292188ab7ffd8c0e5b37bdd1e5a1f474196ffe1653fbebcb6e` |
| CL-02 / CL-08 | `Phase3_0197.G768NonvacuityCandidates` | `Phase3_0197.G768NonvacuityWitnesses` | `bd1677185cdd74b26241f0cde3cab0740c3a267c7e2c4b8a6791ecb964e3f5c4` |
| CL-02 / CL-08 | `Phase3_0197.R221_Bruecken_Lean_Kandidaten` | `Phase3_0197.R221SignedSplitP55Plane` | `2c3023e1f384d41ea0d92219cf2b9ded2f258d8f3d4946e67b4d6994e3fed951` |
| CL-04 | `LocalStar.EnergyTests` | `LocalStar.DeltaEnergyWitnesses` | `7e63afcabf1ff9f7d4b03b5fbd3964ea0bfc191bfd84eb3dc27265ef981a8c7c` |
| CL-04 | `LocalStar.TreeTests` | `LocalStar.FiniteTreeCertificatesAndExamples` | `b63875fbd66969041c911d4e5793b711ef2d2b7e8633775bc538a865c97d9f70` |
| CL-04 | `LocalStar.GroundedTests` | `LocalStar.GroundedResponseIdentities` | `b8e487dd973f6e9e2a851b0faf00b102aedd73e038d29d4e31e1185ee3d0c402` |
| CL-04 | `LocalStar.WiredTests` | `LocalStar.WiredResistanceIdentities` | `2473b8387e424eec17688f25fd7832c35edb04fc5c52f139428e4e89fbf8f483` |
| CL-04 | `LocalStar.ResponseLorentzB13SelectionTest` | `LocalStar.ResponseLorentzB13UnitFormRejection` | `f842d8ba9504edc4bdb5d3ff5f2299f1c0636320e74e7cdac595f837e52ff2ee` |
| CL-04 | `Rootless_F0_A0.RootlessPrototype` | `Rootless_F0_A0.FiniteSubgraphSchurRealization` | `4f5c6169464cf5e1ee078c4b325b495f86819244661743079ac7ad5eff265e85` |

## CL-14 — current coverage (input main, before this proposal)

3,339 registered modules: 2,620 native and 719 comparison. 1,682 native and 489 comparison are LEXICAL_SCAN_ONLY; 937 native and 19 comparison PARTIAL_REFERENCES; 1 native DOT_FULL_FILE_REPORTED and 211 comparison OWNER_HOST_TARGETED_BUILD. All 3,339 have semantic_complete=false. The original catalogue contains 8,249 anchors (6,041 native, 2,208 comparison); an anchor inventory, partial references and a targeted build are not completed semantic review. The archival candidate proposes moving one native module from LEXICAL_SCAN_ONLY to PARTIAL_REFERENCES and adding nine anchors. This paper proposal does not add those duplicate anchors or change semantic_complete.

## CL-17 — original merge vs current reproducibility

The immutable BASELINE.json binds the named 3.0206r archive, 2,499 native and 508 comparison baseline modules, and 70,154 reported environment constants (70,043 non-audit, 111 audit); the original slim native build/export replay is reported, not rerun here. Seventeen additive configuration migrations are current. Do not infer publication or release validation of the removed historical registry from the current deterministic replay.

## CL-18 — literature and novelty status

At input main: 35 ledger rows, 61 ledger-record links across 57 distinct records; 109 literature links and 615 evidence entries. These are counts, not full-text reading certificates. In the ledger 18 are explicitly not read in full, one is not read, 11 have status "-", and other entries have mixed excerpt/account/relevant-section qualifications. Do not convert a missing counterpart or a related abstract into a novelty claim. Continue targeted primary-source comparison for claims being considered for paper selection; 17 new native records in this proposal make no novelty claim.

## Concurrent archival recovery candidate

At exact subsequent main `435c292c6e41a79cb0bd31bcc86a2ccc22cbb059`, Claude submitted `CR-claude-f65949e6a8f34409b7da93db747d73a1` with the missing historical evidence (candidate REPORT). CL-01/02/04/08/17 and CL-06 are now eligible for archival-evidence countercheck rather than requiring an owner supersession decision immediately. The earlier unresolved evidence findings describe the input main; the new archive candidate is not yet independently accepted. CL-03 citation rule is contained here and in the candidate; submit all six relevant legacy dispositions after candidate verification and integration rather than competing event changes. CL-14 and CL-18 remain ongoing.

### Independent archival cross-check (same day)

Library archive `CNNA_3.0206r_NativeReconciled_FullProject.zip` SHA-256 `44f6fb734b4e2522528a82995e636363e96ab1ecef28418309cf8a19cf49f56d` exactly matches the candidate. Independently checked with a newly written script (not executing candidate scripts):

```text
archive SHA, all 15 locators and copied raw members match 9875
26 migration bindings, 10 renames, original and 0203 registry hashes verified
187 historical actual/expected/registry pairs, 31 private: 31
415 bijective constants, all dependency-token sets preserved; 167 unchanged hashes; term equality NOT established
0206 registry additive: 4 modules, 71 keys, 45 exact delta declarations/source hashes
R221 archival supersession + citation rule; all 9 candidate anchor ranges and type/value hashes equal independent reconstruction
PASS: archive evidence; CL-01/02/03/04/06/08/17 admissible for resolution after integration; no new kernel replay
```

All three CL-06 documentation corrections are present at lines 67, 69, 71; CL-06 is separate from the eight partial changes. The five concrete R221 axioms and four axiom-free endpoints are also present in the retained slim-replay axiom log. Six of eight partial changes are thus closure-ready after archival candidate integration and normal independent resolution verification. CL-14 and CL-18 remain open processes. No Lean source changed, no new kernel replay, no self-closure.

## Published archive integration f417b56

Verified independently after the candidate integration: exact receipt SHA-256 40b1df04ff30bce700233a5035360d7f202ab2958bd08cef3ce75f6513425bc4, all 24 evidence hashes, 9 exact source/statement/type/value/dependency matches against the independent reconstruction (literal newline vs escaped newline normalized), retained axiom log exact (4 none, 5 both), 13198 → 13207 targets and no pre-existing release or revision change. CL-01/02/03/04/06/08/17 have individual archive-backed resolution decisions prepared for independent review. This does not close CL-10/12/14/18 or the six R221 open bridges.
