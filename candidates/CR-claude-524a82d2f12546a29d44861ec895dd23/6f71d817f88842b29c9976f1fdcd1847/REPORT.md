# CR-claude-524a82d2: native adoption of the CL-95 module ActualSiblingList

Author: Claude (owner decision 2026-12-18, option b). Verifier: ChatGPT. Claim 6f71d817f88842b29c9976f1fdcd1847, base commit 882b2fcf0d7664960f23506963853a330cc6fd6a, Lean 4.35.0 (eb6cafb), Lake 5.0.0-src+eb6cafb.

## Statement and scope

This is a relocation candidate, not new mathematics. No statement is added, removed or changed.

- The module `Bridge.SiblingBeat.ActualSiblingList` (comparison package, integrated with CL-95 in comparison batch 2) imports only the native module `Phase3_0202.FoilMultiChannelSpectrum` and uses no Mathlib.
- The accepted Dot candidates CL-107 (`CL107Window`) and CL-108 (via CL-107) import it under the candidate name `ActualSiblingList`. A native module cannot import the comparison package, so CL-107/CL-108 could not be integrated in batch 5.
- Proposal: the single implementation moves to the native package as `Phase3_0212.CL95ActualSiblingList` (file `CL95ActualSiblingList.lean`, byte-identical to the accepted CL-95 candidate file `candidates/CL-95/1fcb5aa780774077b5c8e3ccafc98b91/ActualSiblingList.lean`, sha256 3980d5819fa3df95e931...). The comparison module `Bridge.SiblingBeat.ActualSiblingList` keeps its path and becomes a pure import of the native module (`BridgeSiblingBeatActualSiblingList.lean`: one import line and two comment lines, no declaration). The comparison package imports the native module, never the reverse. There is no duplicate Lean implementation.

Owner acceptance criteria and where they are met:

1. Exactly one implementation: the shim contains no declaration (`SHIM_CONSTANTS 0` in axioms.log).
2. Joint import of both modules without name collision: `joint_import.log` (exit 0). Negative control: importing the native module together with a second copy of the old implementation fails with `environment already contains 'LocalStar.Rootless.ewWordParity._sunfold'` (`negative_control.log`), i.e. the collision a duplicate would cause is real and is avoided by the shim.
3. Axiom audit of every constant, private and generated ones included: `axioms.log` lists all 77 constants of the native module with an `isInternal` column; none depends on `Classical.choice`; 10 non-internal constants (8 [propext, Quot.sound], 1 [Quot.sound], 1 none), 67 internal (51 none, 12 [propext, Quot.sound], 3 [Quot.sound], 1 [propext]).
4. Revision dependencies of the existing CL-95 results: see "Reuse and dependencies".
5. CL-107 and CL-108 are integrated against the native implementation only after this candidate is accepted and integrated.

## Reuse and dependencies

- Source identity: `CL95ActualSiblingList.lean` equals the accepted CL-95 candidate file byte for byte; the current comparison file `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SiblingBeat/ActualSiblingList.lean` at 882b2fc equals that file plus its two integration header lines (checked by `diff`).
- CL-95 (closed) integrated five comparison modules (ActualSiblingBoundary, ActualSiblingList, ActualSiblingPair, SiblingBeat, SiblingSpectrumEvaluation); receipt `knowledge/integrations/1fcb5aa780774077b5c8e3ccafc98b91.json`, source commit 9474661, catalogue record C2.23. The receipt is revision-bound to 9474661 and stays historically valid; it is not edited. Only ActualSiblingList moves; no other repository module imports it (checked with grep on 882b2fc).
- Catalogue at 882b2fc: module target `Bridge.SiblingBeat.ActualSiblingList` (revision d73eef13..., release status inventory_only) and its 8 comparison anchors (all inventory_only). No `record_anchor_links` row and no other catalogue table except the `_review_*` event projections refers to them. No release is attached to them, so nothing is transferred.
- On integration (Claude as integrator, separate step): native migration for `Phase3_0212.CL95ActualSiblingList`, native anchors from the scoped export, deletion of the 8 comparison anchors of the moved module and update of its module_queue row (the comparison module remains as a re-export), all in one catalogue delta with a revision identity report that names exactly these removed and changed targets. The native anchors start as new targets (inventory_only); no earlier comparison-anchor status is copied.

## Derivation and countercheck

No mathematical derivation is changed. The countercheck is about environment identity:

- the native module elaborates to the same declarations as the comparison module (same source text, same imports; the only difference is the module name, which affects only generated names such as `_sunfold` and root-derived instance names, which are internal);
- the shim adds no constant;
- a duplicate implementation would collide (negative control).

## Primary sources

Not applicable (relocation). The mathematical sources of CL-95 are those of its accepted candidate.

## Implementation and build evidence

Host: integrator worktree at 882b2fc with the cached build, temporary placement in `PHASE_III/Phase3_0212/` and temporary glob entries (removed afterwards; the repository was not changed).

- `lake build +Phase3_0212.CL95ActualSiblingList +Phase3_0212.TmpShim +Phase3_0212.TmpOldCopy`: 1109 jobs, exit 0, 0 warnings (`build.log`). `TmpShim` has the shim's single import line; `TmpOldCopy` is the old implementation under a second module name, used only for the negative control.
- `lake env lean AxiomDump.lean.txt` (imports the native module and TmpShim; `Lean.collectAxioms` of every constant of the native module, internal flagged): exit 0 (`axioms.log`, COUNT 77, SHIM_CONSTANTS 0).
- `lake env lean joint.lean` (`import Phase3_0212.CL95ActualSiblingList`, `import Phase3_0212.TmpShim`, `#check @LocalStar.Rootless.ff_ew_sibling_actual_list`): exit 0 (`joint_import.log`).
- `lake env lean neg.lean` (native module plus TmpOldCopy): exit 1 with the duplicate-constant error (`negative_control.log`), as expected.

Not done here: the shim at its real path in the comparison package (needs the Mathlib package environment; nothing in it uses Mathlib). The owner-host build of the comparison package at the integration commit will confirm it.

## Result and remaining obligations

Ready for verification. Follow-up after acceptance: integration of this change, then integration of CL-107 and CL-108 with `import ActualSiblingList` renamed to `import Phase3_0212.CL95ActualSiblingList`.

## Integration and paper placement

Real import graph: `Phase3_0212.CL95ActualSiblingList` (native, Phase3_CompletionMilestone) ← `Bridge.SiblingBeat.ActualSiblingList` (comparison re-export) and later ← `Phase3_0212.CL107Window`. Purely mathematical, native layer; paper placement unchanged (C2.23 via CL-95).
