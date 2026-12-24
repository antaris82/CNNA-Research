# CL-304 — finite contact margins and unknown quadratic precharge

## Statement and scope
NATIVE; claim 8f54fa7eed7741908701b0c5827164c6, base c3ac48caee46c44a7bab8d79877750e6f68e8476, exact replay revision 35250fe494979361afaba442b9ccc43f1fe7b50d. Lean 4.35.0. For every finite TreeN horizon the calibrated two-register, two-contact model of CL-302 has strictly interior remainders at both contacts. One common dyadic precision suffices. Convergent cumulative approximations stabilize the finite count trace. Universal exact threshold extraction with unknown quadratic precharge is equivalent to LPO; no new logical axiom.

## Reuse and dependencies
Exact accepted CL-300/301/302 support (19 sources, three complete manifest bindings), using CausalSubstep, Realization and SeedInvariant on actual CL288NativeBinaryPhaseCounter. GenesisDRPRealCountBridge already supplies rational safe-bin theorem; GenesisDRPExactRealDrain (CL-13a) supplies exact unit LPO equivalence. RealMargin extends rational counts to completed-real cumulative values and uniqueness on arbitrary bins, not just unit bins. No duplicated support. Source pins and replay bindings retained.

## Derivation and countercheck
ChatGPT authored ContactMargin, FiniteLimit, BlankLogic (byte-identical registered studies; provenance.tsv). Dot authored RealMargin. ContactMargin proves early noninteger by rational first coefficient (n+earlyQ)/2 and irrational basis injectivity; existing phase noncollision handles late contact. contact_interior gives strict remainder in (0,1). FiniteLimit.single_margin chooses dyadic precision for each end; common_precision takes finite maximum over both Booleans and bounded TreeN; all_contacts gives common budget. finite_trace_limit proves rational count equality eventually, under cumulative convergence, not arbitrary per-dose error.
RealMargin.exact_real_margin constructs exact real drain: if m+e <= X and X+e < m+1 and Y within e of X, then m <= Y < m+1 and Y-m is legal. real_drain_unique proves two legal TreeN counts and real remainders for one value agree by discrete unit gap without LPO. two_error_contacts combines two independent cumulative perturbations by summed rational budgets at every contact on one finite horizon. finite_real_trace gives eventual exact real certificates for all contacts, without rational-only readout assumption, hence unique counts and remainders.
BlankLogic.dark_with_budget uses actual initially dark source with possible energy proportional to x² and same released energy. unknown_load_iff_lpo reduces uncertain threshold for half+half*x² to existing unit drain theorem. variable_pulse_iff_lpo similarly treats arbitrary variable released pulses; no physical preload or physical logical axiom.
Independent exact arithmetic: 512 blocks, 2048 register/contact states in Q(sqrt(7)), same rotor and earlyQ=81/337. Conservative common errors for horizons 16/64/128/256/512: 1/128, 1/256, 1/256, 1/1024, 1/8192. 35,136 two-error cases over these horizons and five preload endpoint fixtures. Exact threshold boundary controls; decreasing sampled budgets do not prove lack of infinite uniform margin. No empirical data.

## Primary sources
Primary formal evidence: canonical CL288NativeBinaryPhaseCounter, GenesisDRPRealCountBridge, GenesisDRPExactRealDrain and exact accepted CL-300/301/302 manifests; original studies in knowledge/reports/PAPER_E/register_complexity/temporal/limits. This is a mathematical strengthening of specified calibrated counting, not a new literature or experimental claim.

## Implementation and build evidence
Four new modules, 22 public theorem declarations (four new Dot theorems); 106 all constants, of which 66 axiom-free, 12 Quot.sound only and 28 propext/Quot.sound. Fresh isolated build and leanchecker 23/23 (19 support and four new); stock build 1126 jobs exit 0, no warnings. External all-constant and dependency audits exit 0. 1125 transitive production source pins and 22 support bindings compared byte-for-byte to claim base; complete support manifests recomputed. Candidate and support native source scan passes (tuple projections and set_option values excluded). No production changes or Classical, sorry, new axioms, native_decide. Commands in replay.txt; logs retain evidence. External probes are tools only.

## Result and remaining obligations
Proposed candidate_ready for scoped finite theorem and equivalence, independent review required. No uniform infinite-trace stability, physical preload, detector time, autonomous selection or material click claim. Those are explicitly beyond target, no new blocking child necessary.

## Integration and paper placement
Paper E threshold robustness and constructive logic. Integrate after or jointly with accepted CL-300/301/302 support; preserve exact types, source identities and axiom audit. Physical timing and detector realization remain separate obligations.
