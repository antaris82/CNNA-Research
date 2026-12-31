# D.2 and E | Correlated groups from two outlet energies

Unsealed ChatGPT research draft for Claude and Dot. Base e9080bd84ee231aef081dfff137f18ff6aa1e62b. Motivation [TomS, #20](https://www.astronews.com/community/threads/a-qft-based-quantum-universe-without-many-worlds.12619/post-157279). No main, paper, registry or release changes.

## Proposed paper passage

Consider two separately evaluated preparations x u and y u of the CL-104 witness outlet at the same pin and geometry. By linear transport (bothInputs) their emitted components are x t_n and y t_n. The energy of the unit tail is L_n = 1 − a^(2n) (ledger). Its subsequent propagation preserves this energy and has zero overlap with the bank mode (escaped). Thus the difference of emitted energies is q = (x² − y²)L_n (contrast). The first step has L_1 = β² > 0 (pulse).

A station j receives this scalar and uses a local reference r_j. We explicitly choose a nonlinear transducer. With z = q − r_j its two writer coefficients are |z| + z and |z| − z. Equivalently the two entries of the E bank are 2|z| and 2z. The actual protected E writer then gives register energies 8z² and zero for positive z, interchanged for negative z. Equality leaves both dark. Each station may have its own pin, binary site, drive and arbitrary positive round count. Occupancy means strictly positive projected energy with the competing projection at zero energy.

For any inhabited index type, a complete group has the same unique binary label at every station. With zero references and strictly ordered squared amplitudes, exactly one complete group occurs at the first outlet step (driven), including unequal nonzero inputs. For example x=2, y=1 gives q=3β². More generally a common unit-tail energy outside the entire reference interval suffices (separated). The proof of delayed transports a complete unit-tail response through arbitrary station-specific further propagation of the isolated tail. It assumes access to its full energy. The station index alone gives no spatial separation.

## Falsification and limits

* mixed proves that two references straddling a common read produce a mixed pair and rule out any complete group. At q=β² take 0 and 2β².
* equalDark proves failure for equal intensities at zero reference. axesAndSum makes the nonadditivity explicit. Opposite unit axes give opposite labels and their sum leaves both registers dark.
* rawDual drives the unmodified E writer with two equal positive outlet coefficients. Both register energies stay positive at every allowed age. No-return alone is insufficient for this readout.
* The sign split and common signal are design choices. There is no derivation of the transducer, signal distribution, spacetime locality, energy cost of driving multiple banks, or autonomous single-world evolution of the combined device. There is no irreversible loss of the competing field, channel frequency law, Born rule, QFT scattering calculation or solution of collapse. A group here describes a pattern of persistent reads for one supplied trial. Distinct trajectories, timing and one fresh event per station remain open. No extension to more than two alternative channel labels is claimed.

## Reproduction and author evidence

From this directory with Lean 4.35.0 and LEAN_PATH pointing at the built native library, run `bash run.sh` and `bash negative.sh`. The latter mutates temporary copies and expects elaboration failures, not proofs of mathematical impossibility. Replay.lean is an external checker only. No Mathlib dependency in GroupOutlet.lean.

Local author run used a source archive of the base plus the Dec 30 FGH cache and deltas. Recompiled all three direct imports from source, checked their Git blob identities against the connector, then rebuilt the draft with warnings as errors. Transitive cache was not independently rebuilt. The full database replay requires Git ancestry absent from the archive. No canonical claim or candidate_ready status.

```
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
PHASE_III/Phase3_0212/CL104Outlet PASS
PHASE_III/Phase3_0184/GenesisDRPProtectedBridge PASS
LocalStars/Completions/LocalStar/BarycentricRealFlow PASS
d748f25e700a28bd79a0cba396801aad3a56468c44744e1d3b3a17670b3eb418  GroupOutlet.lean
Replayed 64 declarations
31 axioms.log
out/Broken.lean:65:41: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
out/Broken.lean:186:4: error: Type mismatch
```

All 31 named profiles limited to propext and Quot.sound. Review request includes an independent clean host check and separate review of the mathematical scope before any adoption.