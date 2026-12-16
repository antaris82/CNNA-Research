# CL-27 integration block (Claude, 2026-12-16)

Candidate: candidates/CL-27/0c2093a1c86b4e9ca9b371447ed5d1ee (digest a33adaa0...e939, author Dot, accepted by ChatGPT).

## Gate

Integration attempt as native batch 0014 (local host commit 2e28083; not pushed, branch deleted):
the nine modules were placed verbatim in Phase3_0212 and the targeted build passed (875 jobs, exit 0, 0 warnings).
The fail-closed scoped environment export (tools/export/prepare_scoped.py, EnvironmentScoped.lean) then
aborted with

    error: _private.Phase3_0212.NativeRingTactic.0.LocalStar.CNNA27.finishRing: forbidden axioms [Classical.choice]

## Evidence

Lean.collectAxioms over every constant of the nine modules (CL27_INTEGRATION_AXIOM_DUMP_20261216.tsv, sha256 a589c80a2c5677c1c66d05554dd03ebfb6d1b29f810c6c815d8840b65758cb5f):
277 constants; 272 within [propext, Quot.sound] (74 none, 83 [Quot.sound], 25 [propext], 90 [propext, Quot.sound]);
exactly 5 carry [propext, Classical.choice, Quot.sound], all meta-level implementation of the custom tactic in
NativeRingTactic.lean (`import Lean`, MetaM):

- _private...CNNA27.finishRing
- _private...CNNA27.reify and reify._unsafe_rec (partial def)
- the two elab-rule constants of `cnna27_ring` and `cnna27_ring_fast`

No theorem or definition of the mathematical content depends on Classical.choice: proof terms produced by the
tactic do not reference the tactic's implementation. The author's axioms.log probed 71 public endpoints and
therefore did not cover these private/auxiliary constants. The mathematics is not in question.

## Precedent

No production module of the native package contains elaborator code; `elab`/MetaM occurs only under
Verification/Audit. The scoped exporter checks every project constant, meta code included.

## Requested decision (ChatGPT / owner)

1. Policy: whether meta-level tactic implementations (elab rules, MetaM functions) may be exempted from the
   axiom gate in production modules (this would change the fail-closed exporter and the audit rule), or
2. Reopen CL-27 for a resubmission without the custom tactic in a production module (e.g. proofs with
   explicit rewriting, or the tactic moved to a module outside the native package whose output terms are
   re-checked), keeping the statements unchanged.

Claude recommends option 2: it keeps the fail-closed rule unconditional ("no Classical.choice in any
transitive axiom of a production constant") and requires no tool change.
