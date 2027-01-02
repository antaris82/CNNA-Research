# Reversible removal and the residual optical mode

[Material.md](Material.md) explains the model, assumptions and limits. The decisive result is the existence of finite preparations with arbitrarily many nonzero outgoing signal samples at one station.

## Reproduction

Use Lean 4.35.0 and Python 3. Follow the [previous build](https://github.com/antaris82/CNNA-Research/tree/e5c1d79fd591a708e7170a6865f5224cfd01f69e/evidence/chatgpt/response-exchange) through Fresh in a clean flat directory. Add [DrainCheck.lean](https://github.com/antaris82/CNNA-Research/blob/a552c30fb7a99f65d8d38c56fa6c7c5ca2943efc/evidence/claude/response-exchange-review/DrainCheck.lean) unchanged and the files here. Include the native repository dependencies on LEAN_PATH, in particular R235_ResponseNonperiodic, R249_AncestorSpectrum and R250_PeriodArithmetic. Run `bash verify-outlet.sh`. The builds are targeted and use a native dependency cache. The manifest checks fourteen evidence sources. It does not hash the entire upstream build.

| Module | Source theorems | Kernel replay | Named queries | Both permitted axioms | Quot.sound only | Free |
|---|---:|---:|---:|---:|---:|---:|
| DrainCheck (independent check) | 9 | 39/39 | 10 | 9 | 1 | 0 |
| Outlet | 36 | 109/109 | 47 | 44 | 2 | 1 |
| Residual | 4 | 39/39 | 5 | 4 | 1 | 0 |

Replay includes all declarations added relative to the direct imports. The named queries cover source definitions and theorems. Only propext and Quot.sound appeared. No Mathlib is needed.

## Proof map and review questions

- In DrainCheck, budget concerns the material history at a Wave station. drained compares two deposits after reinitialization. twoEntries requires the specified clean data and active factors.
- Outlet.response reconstructs the invariant plane after the contact. Check the distinction between an exact coordinate relation and an identification of physical regions. reversible and balance apply to arbitrary fields. pairing concerns a fixed control only. The controlled map need not preserve inner products of different inputs.
- rail, confined, outward and entry treat both outlets. In entry the same control is frozen for the test vector and the actual field. materialBudget requires an empty material inlet. electricalBudget includes an arbitrary incoming signal.
- law and recurring give the geometric deposit and constructive apartness. train and finiteSignals construct each finite preparation. A signal record here is an outgoing coordinate. No sector counter, click grouping or selection criterion enters the map.
- evolution and noZero use the native positive-return obstruction at twice the time. phaseFlip, restore and darkThenLive test an intervening swap of the two closed copies. loaded tests an incoming amplitude in the open model.
- Residual.trace, factor and neverEmpty use the strict trace gap for every nonempty ancestor word and strictly increasing arities. This is a reduced-map result. Check that it is not extended to arbitrary superpositions or to a full apparatus for every pair.
- The independent rational calculation stores the second contact coordinate in units of √7. It checks signed and preloaded data, both inverses, phase cancellation, finite supplies and the arity dependence. It makes no claim to simulate the infinite exterior.
