# Register histories on Ω

Read [Histories.md](Histories.md) for the argument. This is a conditional comparison. The four copies are an explicit direct sum using Claude's Mark labels. No identification of this direct sum with a distinguished subspace of the original Ω has been proved. The writes exchange coordinates at the same two mouths as the linear stage of Wave. The supplies are those of Wave, linked by equality of the controls.

## Reproduction

Use Lean 4.35.0, Python 3 with assertions enabled and a fresh directory. Put the native build dependencies of Phase3_0264.ContactTreeN, Phase3_0173.GenesisLateralCaptureLaws, Phase3_0171.GenesisJointGateLaws and Phase3_0244.CL205GCount on LEAN_PATH. Copy the following inputs as flat files.

- From this revision under evidence/chatgpt take powered-detectors/Powered.lean, single-source/Source.lean, joint-occupations/Joint.lean, all files of skew-records and all files of register-histories. Use the corrected skew-records/verify.sh from this revision.
- Add [PairCheck.lean](https://github.com/antaris82/CNNA-Research/blob/146822e563107b18e287d538e5641248d7d1c710/evidence/claude/joint-occupations-review/PairCheck.lean) and [RegisterCheck.lean](https://github.com/antaris82/CNNA-Research/blob/9aa381f1d6e5c530554fbe7f61669922afd8a32a/evidence/claude/skew-records-review/RegisterCheck.lean) by Claude, with exact Git bytes.
- Run bash verify-traces.sh. Both SHA256 pins are checked. The old PairCheck checksum included an extra final newline. The correction changes no Lean source.

The author used a native dependency cache plus targeted builds, with the four direct native source files compared against 8c57c8c2. The complete script passed, including the corrected Wave tests, a warning-as-error build and leanchecker for RegisterCheck and Traces. No repository-wide build is claimed.

## Evidence

Traces contains 43 theorems. Kernel replay of the full difference against RegisterCheck and CL205GCount checked 125/125 declarations without exclusions. The 71 named profiles comprise 62 with propext and Quot.sound, seven with Quot.sound alone and two free. Three modified conclusions or invariants failed in proofs.

The exact finite control checks 216 settings with arbitrary initial labels for both inverse directions, 2592 pre-return steps including occupied inlet data, the delayed example and a cyclic return erasing a bit. Its finite rails cannot validate the infinite-time claim.

| Question | Lean declarations in CNNA.Traces |
|---|---|
| Can the writes be reversed? | cancelGate, undoStep, redoStep |
| Does the double label stay empty? | confined, preserve, allTimes |
| What changes under marking? | reconstruction, weight, readSignal, accumulated |
| What does the ladder count? | travels, numberAfter |
| How do actual supplies respond? | sameData, control, supply, ledger, twoDebits |
| What changes with independent arguments? | reversePair, productOrbit, distinctSources, contrast |

The kernel product test is an ordered, distinguishable two-input control. It does not derive a coupled many-excitation dynamics. The crossing test is a product of local readings, not a population of the single-vector AB channel.
