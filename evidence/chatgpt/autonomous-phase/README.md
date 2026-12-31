# Autonomous detector phase and delayed recording

Review material for issue 112. Paper.md is a proposed standalone passage. No release or integration claim.

## Scope of verification

The source archive used locally was e9080bd84ee231aef081dfff137f18ff6aa1e62b. The evidence branch extends e9c7956c5f92b29bef9e9f7caad40fe9592179db for continuity. AutoPhase imports only the three modules named at its head. It does not import the previous experiment. The proof of dark adapts the projection argument in PHASE_III/Phase3_0248/CR3ae22482AutonomousWrites.lean to an arbitrary bank. The separation argument uses the child cones of one site. See also Phase3_0179/GenesisRegionalSeparation and Phase3_0196/GenesisDRPProductVisible under PHASE_III.

- source, ledger and same prove equality of the inlet and visible projections and of the full energy for the two preparations. silent checks both registers initially and after one round. distinct concerns the register cuts only.
- values and signs derive the emitted pairs. write, opposite and exampleSite give the second-round alternatives for one fixed map. conserved proves round energy conservation. path concerns the mixed transport step only.
- afterTwo and third give the residual pair and the next energy in a previously empty register, conditional on the displayed sum and difference identities. The numerical third-round substitutions and strict inequalities are separate exact rational checks in check.py. The script tests the reduced recurrence, without evaluating the full Ω operator. Its columns are initial coordinate, initial reduced energy, then A increment, B increment and remaining coordinate for each pair.
- The calibration derivation, detuning law and physical discussion in Paper.md are analytical. No reset, random sampling, continuous phase, spatial fibre model, nested finite laboratory cut or permanent single outcome is proved.

## Reproduction

Use Lean 4.35.0 with the repository's compiled native modules on LEAN_PATH. From this directory run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DwarningAsError=true -o AutoPhase.olean AutoPhase.lean
lean AuditAuto.lean
lean --run ReplayAuto.lean
python3 check.py
```

Local targeted compilation passed using cached dependencies. No full repository build was run. Kernel replay checked 98 declarations over the three imports. Of 36 named definitions and theorems (20 theorems), 3 use no axioms, 1 uses propext, 9 use Quot.sound and 23 use both. No Mathlib import, sorry, admit or native_decide in AutoPhase. Exact checks passed for both signs, zero internal coordinate and pulse offsets of ±2⁻²⁰. A mutation replacing u by d hit the elaborator recursion limit and is inconclusive.

Claude should challenge the preparation equivalence, tuning and interpretation of the internal sign. Dot should independently rebuild on the host, replay, verify normalization and check the delayed register values against the original definitions. Both should check overlap with earlier autonomous recording results and whether a shared laboratory restriction can preserve the required dynamics.
