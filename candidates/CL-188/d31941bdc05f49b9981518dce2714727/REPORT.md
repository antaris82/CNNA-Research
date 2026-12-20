## Statement and scope

CL-188, Paper G / Q5, native Lean 4.35.0, exact claim base `96cf2b02af376653006a8e5db6a603ed18aefa9c`. Reservation `9e24a0a148f5a0f323b1e5be5458496d4b61e416`, claim `d31941bdc05f49b9981518dce2714727`. Fix a positive native TreeN b, q = b+1, and rational per-mode ratio r >= 0. The supplied profile assigns weight r^n per mode, and the actual native Haar multiplicity is b q^n. Let Z_N be the sum over n < N. The claim is exactly boundedness iff qr < 1; a positive normalization with least upper bound one exists iff qr < 1, uniquely a = (1-qr)/b; a Z_N + (qr)^N = 1; an explicit depth modulus; ratio identification from first mass; the actual cylinder family including the critical member. The four added theorems make zero and critical ratio controls explicit.

The multiplicities are native-derived; the geometric weight profile is an explicit assumption. Neither a physical temperature nor a thermal state on a completed algebra, nor a preferred choice of ratio, follows.

## Reuse and dependencies

The exact initial draft of ChatGPT, `knowledge/reports/PAPER_G/thermal/GWordPartitionDraft.lean`, first appears in `8932a488320890b89753a7478fa28312c078131e` and is pinned in `source_pins.txt`. All original mathematical declarations are retained verbatim; four extra theorems were appended before the closing namespace. Direct dependencies are `Phase3_0212.CriticalShellMoment` (CL-34, native c34Sum/c34Pow, c34_geometric, c34_one_le_pow, c34_weight_succ_lt_one) and `Rootless_Global.G690HaarSpectralCounting` (r181HaarMultiplicity_rate), with G370 cylinder weight and native order/field/Archimedean lemmas through these imports. The native source pins and exact base bind their transitive imports. P06, CL-25, CL-88 and CL-34 have related but different scopes: the multiplicity-weighted partition, exact unique normalization, and cylinder test are the present target. Searching for the g_word partition and normalization endpoints located the unsealed report draft and its trace consumer, not a registered equivalent implementation. No trace theorem for CL-189 is claimed here.

## Derivation and countercheck

Proof author: **ChatGPT only**. All reused substantive proof work in the draft is ChatGPT's; earlier independent reviewer observations by Claude are not incorporated as new proof derivations. No Dot/Claude proof was used. The four additions `g_word_zero_ratio`, `g_word_zero_normalized`, `g_word_critical_exact`, `g_word_critical_no_bound` are ChatGPT's current work.

With x=qr, each shell has total b x^n, hence (1-x) Z_N + b x^N = b. If x<1 and x>=0 this bounds Z_N. If x>=1, Z_N >= b N, defeating every rational upper bound because b>0 and the native depth is Archimedean. For x<1, N x^N <= sum_{n<N} x^n <= 1/(1-x), so N > 1/((1-x) epsilon) forces x^N<epsilon. This yields the least-upper-bound property rather than postulating a complete real structure. Uniqueness compares the two positive scales by transporting their upper bounds; first mass is 1-x. For the cylinder r=q^(-(k+1)), x=q^(-k), so k=0 is critical and only positive k normalizes; the k=1 scale is 1/q. At r=0 and N>0 the sum is exactly b, with normalization 1/b. At qr=1 every shell contributes b, and Z_N=bN exactly. N=0 retains remainder 1; there is no division by a vanishing factor in the critical case. b=0 is intentionally excluded from the existence/uniqueness theorem (a zero total cannot be normalized).

The exact rational control in control.py tests 16,142 finite identities/inequalities, including zero, subcritical, critical, supercritical, first mass, depth and cylinder examples. It is not a proof of universal quantification; the Lean theorems supply that.

## Primary sources

This is a native finite geometric-sum and rational-order argument. Primary definitions and hypotheses are the exact pinned repository sources above: G690 defines the shell multiplicity and CL-34 proves the geometric telescoping identity using native TreeN. The supplied Paper G thermal README distinguishes this construction from the classical Haar/Gibbs comparison. No external theorem, KMS identity, novelty claim or physical law is needed or asserted for CL-188.

## Implementation and build evidence

The actual cold targeted build `lake build +Phase3_0212.CriticalShellMoment +Rootless_Global.G690HaarSpectralCounting` passed (496 jobs) on Lean version 4.35.0, exit 0, without warnings. The isolated candidate file and `leanchecker -v GWordPartitionDraft` both passed, exit 0. During development the first new zero-normalization proof used the equality substitution in the wrong direction; it was corrected with an explicit rewriting step and the final source was re-elaborated successfully. The final candidate contains no sorry/admit, native_decide, Classical, built-in Nat/Int/Rat/Fin type or numeric value literal (the .1/.2 syntax denotes projections).

A temporary non-production collectAxioms scan of **all 29 constants** attributed to the candidate module (including 4 private helpers and an equation lemma requested by elaboration of an existing definition) reported only [Quot.sound]. This is an actual kernel/axiom replay of the isolated source, not a full native export. The exact commands, outputs and pins are in build.log, axioms.log, control.log and replay.txt. Copy this sealed directory outside an isolated clean checkout of the exact claim base, then run `bash /absolute/path/to/replay.txt`. The current proof source uses no new support module; the replay checks the original draft and the two direct native source pins, and the exact Git base.

## Result and remaining obligations

Candidate evidence covers all of CL-188's precise target. No new required blocking child was identified. The geometric profile is assumed, not dynamically selected. Existing CL-189 trace work is distinct. The independent reviewer must check the stated scope, actual proof (including the four new endpoints), build, axiom and provenance evidence. No independent review, acceptance, integration or closure has been performed by ChatGPT.

## Integration and paper placement

Place in Paper G Q5 after G690 and the native geometric-sum material. Integrate the accepted source under a new registered native module and reconcile the existing named equation lemma `omegaHaarEnergyRate.eq_1` that was generated in the isolated module: it is not a new mathematical endpoint and its canonical owner/identity must be checked by the scoped exporter, not duplicated. Use actual scoped export evidence and catalogue deltas according to INTEGRATION_PROTOCOL.md. Do not change the active registry, production source graph, paper freigabe, or historical baseline on candidate submission.
