# CL-115–126 · Source handoff and review guide

**19 December 2026.** Thirteen unsealed Lean drafts support twelve obligations. The canonical review database records assignment, candidates and decisions. A successful replay establishes that the listed draft proofs elaborate and check under their stated hypotheses. It confers no candidate seal, integration decision or paper release.

## What to read once

Paper E supplies the calibrated record pair, conditional reads and limits on source-to-register inference. In F, quote the pair \((G a^2,G b^2)\) with its binary-site, partner and round hypotheses. State the reciprocal and unit-budget premises when turning it into weights. F introduces the trace contracts, shared carry and clock coordinates. Discuss the proposed record-to-counter link at the end of F. E requires no result from F.

Use the [frozen Foundation](https://github.com/antaris82/b-ary_tree/blob/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper/main.pdf) for word conventions (§3.1, Props. 3.1 and 4.1, Eq. 1), scalar order and apartness (Eq. 10, Prop. 13.3, Thm. 13.4) and logical distinctions (§15). Cite B for generic bisection and logical principles. Keep the actual local inequalities and witness requirements visible in E. F should say explicitly which end of a word receives an observation. Prepending a child in the Foundation and appending a future observation in CL-122 are distinct operations.

## Draft index and review boundaries

The directories preserve the historical search paths. The paper column identifies the proposed primary exposition. The numbers count explicit public `theorem` declarations.

| Task | Paper | Source | Count | Review focus |
|---|---|---|---:|---|
| CL-115 | E | [NormalizedRecordLogic](2026-12-16-NATIVE-LUDERS/NormalizedRecordLogicDraft.lean) | 4 | Universal zero-or-positive left support on normalized pairs is equivalent to LPO. The weight identities require a supplied gain reciprocal. The inverse dichotomy quantifies over the logical record for all amplitudes. Check the normalized inverse variant and finite-prefix example separately. |
| CL-116 | E | [ConditionalProjection](2026-12-16-NATIVE-LUDERS/ConditionalProjectionDraft.lean) | 9 | Conditioning a vector read uses explicit `ApartW` for its energy. Positive energy gives propositional inhabitation. Audit the binding to `p3dl_state_conjugation` before stronger instrument claims. |
| CL-117 | E | [DRPSelectiveAxes](2026-12-16-NATIVE-LUDERS/DRPSelectiveAxesDraft.lean) | 3 | Both normalized reads require the two branch reciprocals and the gain reciprocal. The two-age repeatability result concerns the pullback. A physical forward update remains unproved. |
| CL-118 | E | [RegionalLuders](2026-12-16-NATIVE-LUDERS/RegionalLudersDraft.lean) | 4 | Separate branch inverses in the weighted identity from the total inverse for normalization. Zero-vector cases bypass branch inversion. Check disjoint support and regional algebra membership on the proposed DRP realization. |
| CL-119 | E | [PhaseInstrumentCondition](2026-12-16-NATIVE-LUDERS/PhaseInstrumentConditionDraft.lean) | 4 | `p59Branches` supplies the three outputs. Unit read and total weights use the total reciprocal. Positivity assumes nonnegative scale. Weighted reconstruction assumes all three branch reciprocals. Supply zero-branch cases separately. |
| CL-120 | F | [BornCounterBridge](2026-12-16-NATIVE-LUDERS/BornCounterBridgeDraft.lean) | 4 | `ff_vn_native_born_counter` conjoins register identities and total count for supplied rational amplitudes and a half-step grid. The period result is separate. Derive a detector state map, intertwining and seed or a precise obstruction. CL-109 gives finite-time coexistence on its feeder. No IID law follows. |
| CL-121 | F | [JointTrace](2026-12-16-EVENT-IDENTITY/JointTraceDraft.lean) | 14 | Conflict persists under immutable extension. Unique labels persist only if compatibility survives. Pairwise compatibility can miss joint conflict. The equal-ledger witness varies source amplitudes. A fixed-field detector witness remains open. |
| CL-122 | F | [ResidualTrace](2026-12-16-EVENT-IDENTITY/GrandAttack/ResidualTraceDraft.lean) | 5 | For a supplied language, residual equality tests every suffix. `extend w o = appL w [o]`. A synthetic pair language separates present reads from future behavior. Justify restrictions to admissible continuations independently. |
| CL-123 | E | [EventBoundary](2026-12-16-EVENT-IDENTITY/GrandAttack/EventBoundaryDraft.lean) | 11 | Opposite rational endpoint labels, soundness and local robustness give a point without any finite certificate. Cross-time uniqueness uses persistence and per-time uniqueness. The calibrated circle path gives coexistence under nonzero gain and both nonzero amplitudes. A full interior apartness proof remains separate. |
| CL-124 | F | [DiscreteResource](2026-12-16-EVENT-IDENTITY/DiscreteResource/DiscreteResourceDraft.lean) | 14 | A serial scan with one shared residue in [0,1) and nonnegative unit-sum list returns that residue with one carry. Rotation transports the seed. Repetition with unchanged seed repeats the label. CL-120 uses a different, parallel state. |
| CL-125 | F | [NativeClock](2026-12-16-EVENT-IDENTITY/NativeClock/NativeClockDraft.lean) | 29 | The pure orbit from slot zero first returns after q steps. The supplied k/q coordinate links the cycle to a drain. Energy alone cannot distinguish the modes. A count of prior visits needs extra state. |
| CL-126 | E | [CoupledPreparation](2026-12-16-EVENT-IDENTITY/CoupledPreparation/CoupledPreparationDraft.lean) and [ShiftRecord](2026-12-16-EVENT-IDENTITY/GrandAttack/ShiftRecordDraft.lean) | 17 + 8 | The additive obstruction requires a dark detector-only read. Joint encoding and two swaps route a chosen preparation, with both outputs possible on coherent combinations. The reversible shift transports one or two pre-existing tokens. Establish independent admissibility before inferring exclusivity. |

## Provenance and corrections

* PR 55 at `c74e042a45456b140205d5fa36989018d675f57d` supplies the six unchanged native Lüders drafts. The three historical catalogue events were read in order, including their corrections. The replay covers both `ff_vn_regional_luders_normalization` and the replacement `ff_vn_pythagorean_mesh`.
* The handoff at `dda5e92de2145e1a1761a147498c3b77ca500bdc` supplies seven drafts. The first compilation produced 3 errors in JointTrace, 2 in DiscreteResource and 7 in CoupledPreparation. Parentheses delimit the two negative witnesses. An explicit half identity and congruence of the pair map repair the scan proof. Function congruence, explicit mode arguments and unfolding the local mode repair buffer rewrites. ShiftRecord used two deprecated lemmas. Four files changed in proof bodies only. Definitions, statements and hypotheses are unchanged.
* The 16 December reports describe their original runs. The [old registration specification](2026-12-16-EVENT-IDENTITY/registration.json) retains predecessor hashes and the former six proposals. Its retired writer required a direct child of `ffa55d2`, the then-current catalogue head and matching remote base. It could edit the local catalogue. The writer is now disabled. Do not apply those rows or the old PR deltas again.
* The [manifest](REPLAY_115_126/manifest.json) maps every delivered file in the two historical directories to its original Git commit and blob, corrected SHA-256, and, for Lean, task, direct imports and declaration count. The two local SHA256SUMS inventories cover their corrected subdirectories.

## Replay

The native source base was `fcfa0ab7754f898dc3fe22afba1829be82636fbe`. The targeted run reused compiled dependencies from `b17b9d542c35fbc89c035da53dc1caa162f574a0` where native sources were unchanged and compiled missing dependencies separately. The thirteen drafts were compiled afresh in a temporary directory on Lean 4.35.0 with no warnings. Each passed [leanchecker](REPLAY_115_126/leanchecker.log). A [joint import audit](REPLAY_115_126/HandoffAudit.lean.txt) inspected [532 constants](REPLAY_115_126/axioms.tsv), including private and generated declarations. Of these, 378 used no axioms, 47 used only `Quot.sound` and 107 used both `propext` and `Quot.sound`. All 126 explicit public theorems are included.

Four Python controls reproduced the stored outputs, three byte-for-byte logs and the normalized counts in `results.json`. These are finite checks. The two earlier standalone ZIP control counts mentioned in the old handoff were outside this run. This targeted replay leaves the full host gate and formal candidate review to the ordinary workflow.

To reproduce from the repository root with the pinned native toolchain, first build the direct imports, then run [the verifier](REPLAY_115_126/verify.py) under Lake. The first command is unnecessary when those imports are already built.

```sh
verify=knowledge/reports/PAPER_E_CANDIDATES/REPLAY_115_126/verify.py
python3 -I -B "$verify" --build-imports
lake env python3 -I -B "$verify"
```

A candidate author should reserve one obligation, preserve the cited predecessor, isolate the endpoints actually covered and include fresh build and axiom evidence with the sealed claim. Keep any uncovered portion explicit. Independent review, integration verification and paper review remain separate decisions.
