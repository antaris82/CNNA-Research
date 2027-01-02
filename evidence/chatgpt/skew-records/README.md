# Reproduction and scope

Read [Wave.md](Wave.md) for the argument. This is a separate comparison model. The two optical ports recirculate and the signal is a local coordinate. It replaces the prior occupation table for this test. It does not derive that table or a quantized source.

Use Lean 4.35.0 with native dependencies of 432922b8517366749e4cbf1b893467e78de246b7 built and on LEAN_PATH. In an isolated directory place these files and the following unchanged imports from evidence/chatgpt at that revision.

- powered-detectors/Powered.lean
- single-source/Source.lean
- joint-occupations/Joint.lean

Add [PairCheck.lean](https://github.com/antaris82/CNNA-Research/blob/146822e563107b18e287d538e5641248d7d1c710/evidence/claude/joint-occupations-review/PairCheck.lean). Run bash verify.sh with Python 3 and assertions enabled. The script writes local build products. Only the required targets were rebuilt, using cached native dependencies. No full repository build is claimed.

## Checks

- PairCheck replayed 107/107 against Joint on the author's machine.
- Wave has 46 theorems. Warning-as-error build and leanchecker passed. Replay of the environment difference against PairCheck checked 104/104 declarations. The 67 explicit axiom queries cover named definitions and theorems. Three were free, two used Quot.sound alone and 62 used propext and Quot.sound.
- checks.py uses six cyclic slots per rail over five steps before any return. It checks 216 parameter triples, 1080 exact transitions and inverses, two signal examples and the exchange sign. This finite control does not prove indefinite transport.
- mutate.py checks rejection of an erased old B amplitude, the opposite outgoing cut and a missing inverse amplifier. All three failed in proofs.

## Lean references in CNNA.Wave

| Claim | Declarations |
|---|---|
| Linear transport and two-port determinant | iso, inverse, fresh, archive, minor, alternating, twoInputs, accessible |
| Rail span and its projected component | retains, noReturn, crossHistory |
| Nonlinear device and exact undo | balance, track, gain, recovery, restart |
| Whole cut including modes outside the rail span | foreign, localKeep, regional, history |
| Fresh writes and two local debits | singleWindow, Paid, debitAt, simultaneous, delayed, counterexample |

The regional proof uses ff_lateral_limit_outgoing and PairCheck.lasting. The former acts before the new mouth rotation. Applying an energy increment for the bare shift directly to the complete step would omit that rotation. The projected history and the unprojected debit experiment have different initial conditions. Paid describes local energy transfer only. The table of rational amplitudes in the note is checked separately in Python. The Lean counterexample uses positivity, exact debit identities and a surviving B coordinate.
