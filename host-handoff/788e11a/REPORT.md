# ChatGPT host handoff: five accepted candidates (2026-12-21)

**Status: PREPARED AND TARGETED LEAN CHECKS PASSED; REQUIRED SCOPED EXPORT FAILED; NOT AN INTEGRATION OR QUEUE REQUEST.**

Canonical base: `22817b086c2e407aec9c25e16a9fdf995bed3cfc`.
Canonical control at preparation: `c66a19d1551f2ada2de55077b01cd037ca9b54d3`.
Exact source-only commit: `788e11a13440879f7168f437f154088c62e6578a` (parent canonical base; tree `0304caa0832aad8cf72362824947764bcb084111`); retained under `evidence/chatgpt-prep-788e11a`.
The original local build commit was `74e6443081848bc3845c789f54d3ad9427683e5f`, exactly the same tree. Targeted build and axiom probe were rerun on the reconstructed remote commit; the probe outputs match byte for byte. All 19 changed Git blob identities and the tree were compared with the remote Git objects.

| Task | New Lean modules | Scope |
|---|---:|---|
| CL-140 | 4 | Native memory cost and price thresholds |
| CL-214 | 6 | Ordered events, native cuts/ranks/frequencies and writer recurrence |
| CL-238 | 2 | Schur conflict and conditional alternating order |
| CL-239 | 2 | Global shared-row agreement/discrepancy |
| CL-240 | 3 | Finite compatibility, escape, and unit-tolerance obstruction |

All five were candidate_accepted at the pinned base; exact digests, claims, acceptance events and descriptions are in PREP_TARGETS.json. Claude issued the acceptance decisions. The supplied author manifests and candidate file hashes were checked against the sealed candidates; pinned support hashes were checked at the claims' bases and current canonical sources. No proof-body change: import paths only for the new native modules. Existing published support sources are reused unchanged, with already-published provenance header and import-name substitutions accounted for. The map has 17 additions and 29 distinct reused modules. Every pre-existing registered module source remains byte-identical. The additive configuration shape was checked by the production configuration migration helper. No receipt, migration, catalogue delta, paper release, or review state was emitted.

## Material actually executed

Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
- `lake build +MODULE:olean` for exactly the 17 names in modules.txt; exit 0, 1254 jobs (includes cached prerequisites). Repeated on exact source commit: exit 0. No full build.
- `lake env lean -DmaxRecDepth=20000 -DwarningAsError=true EndpointProbe.lean` on all 17 modules: exit 0, 860 owned constants, 223 noninternal theorems, no axioms outside propext and Quot.sound. Exact probe source and log included.
- `lake env leanchecker -v MODULE` for each of the 17 names on exact source commit: all 17 exit 0; log included.
- `python3 -I tools/export/prepare_scoped.py --out EXTERNAL_OUTPUT --module ...` using all 17 added and 29 reused modules (scoped-modules.txt): clean source commit, exit 0, PREPARATION.json retained. This is only exporter preparation.
- `lake env lean -DmaxRecDepth=20000 EXTERNAL_OUTPUT/EnvironmentScoped.lean`: exit 1; first missing object is Phase3_0205/FoilO6CutoffPhase.olean. There were 907 missing direct canonical project import roots in the available local cache (1333 project imports, plus Lean). The production scoped exporter deliberately retains its complete canonical header. Raw failing output is retained, no PASS claimed. DeclMetaScoped/PremisesScoped were not executed. No attempt to change the exporter, run a full build, or weaken the gate.

## Required host continuation

1. On a host with complete compatible compiled prerequisites, obtain the immutable source-only commit above, verify its parent/tree and that the worktree is clean. Import the attached evidence archive and verify SHA256SUMS. Check current main and acceptance states; if main advanced, follow the current production protocol, preserve exact prior evidence only if unchanged inputs are demonstrated, and regenerate all current-base metadata. If another actor already integrated any task, avoid duplication.
2. Run the required scoped exporter for the 46 names in scoped-modules.txt (17 new, 29 existing reused), using a new external output path and the exact source commit. Export all required rows and actual declaration metadata. Check all existing rows against the active baseline plus overlays. Do not treat the supplied failed output as evidence of success. Re-evaluate the exact native registration shape and target scope.
3. Prepare the real catalogue delta, per-task receipt/overlays, additive configuration migration event, and actual gate evidence per INTEGRATION_PROTOCOL.md. Submit a complete full-lane request only when valid on current main. Claude can provide the host exporter execution and independent review, but must not be recorded as scientific integrator for the jointly authored candidates when that would exhaust the independent verifier pool. Dot or ChatGPT may integrate if the remaining verifier is independent of proof authors and integrator.
4. Only use the designated coordinator for publication. Independent receipt verification and administrative closure remain separate. This handoff is not a request to merge either evidence branch.

The baseline and published main/control remain unchanged by this preparation. No GitHub Actions were started.
