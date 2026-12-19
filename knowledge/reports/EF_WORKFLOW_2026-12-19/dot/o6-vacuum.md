# O6 oscillator vacuum: two native candidate drafts for Paper F / E

Status: isolated Lean draft package, not registered, reserved, sealed, integrated or independently reviewed. Base Git commit f417b56295a9d73a354991c28b4f61661edbf83a (tree 971cfe402901f6f0b7ce39dfe475e299c297c3b4). The observed successor 040f0edf0cf7b52be5e083ee8edab8caf947b928 changed only eight catalogue event files; the replay is pinned to the former. No repository write. The matching proof obligations, if accepted into the programme, should be registered by the catalogue role before starting the reservation and sealing protocol.

## ArmVacuumDraft.lean

- Uses actual finite O6 taper levels, not a respecified oscillator. For r ≥ 0, nonempty window M, and active mode j ≤ M, proves h_M(j)=r+2r j(M−j)/M and h_M(j) ≥ r. For r>0 and 0<j<M the inequality is strict. The existing endpoint pair gives r at both endpoints. Outside the window, unit modes can have measured oscillator energy zero; hence this is not a minimum claim on the complete Ω carrier.
- Proves the exact signed error h_M(j)−r(2j+1)=−2r j²/M and native scalar convergence for each fixed j. The threshold for reciprocal accuracy is constructive (twoPow k); the native convergence algebra handles multiplication by the fixed coefficient. The final read-limit endpoint applies this to the actual Haar mode and energy pairing, eventually in its window.
- At the limiting level, the fixed first mode has eigenvalue r in the diagonal description. Every positive age has ≥r+2r, with equality at the first positive age. For finite coefficient ledgers the excess quadratic form is bounded below by 2r times the excited coefficient mass; if r>0 and excess vanishes, excited mass vanishes. For interpretation as a superposition, use a coefficient list with each age represented once in the existing orthogonal arm basis. The coefficient theorem does not assert operator convergence or a closed form/operator domain on the Hilbert completion.
- Existing dependencies: ff_o6_taper_energy_level, ff_o6_energy_endpoint_pair, ff_o6_window_reciprocal_count, ff_o6_lateral_unit, TreeR convergence algebra. Proofs use the native scalars and kernel-checked polynomial equalities.

## TransportVacuumDraft.lean

- Defines the vacuum vector read on maps of the actual named Haar energy completion. It is normalized on identity, and nonnegative on J∘K provided J is adjoint to K in the same energy pairing.
- Existing ff_lateral_limit_arrows maps the first outgoing arm mode to the next. The result is a unit vector orthogonal to the input and not in its scalar line. This is a genuine test of the actual named Ω transport, not a comparison with an invented shift. On a two-edge window the expectation changes from r to 2r in that step (while total Haar norm is unchanged).
- Under the *separate* imposed hypothesis of a constant positive harmonic spacing 2r on all inlet steps of the same bilateral word, the existing drift theorem rules out any global lower bound. This excludes that extension, not alternative joint dynamics, a dressed ground state, or an invariant state for another observable algebra.

## Controls, sources and next proof

- check.sh gives the isolated build/replay and audit. Audit.lean.txt is a temporary external audit driver only, not a candidate import or registered module. The axiom TSV enumerates every declaration originating in the two draft modules, including generated and private helpers. exact_controls.py independently checks the numerical identities with rational arithmetic; it does not replace the Lean checks.
- Comparison only: P.A.M. Dirac, *The Quantum Theory of the Emission and Absorption of Radiation* (1927), §1, p. 244, Eq. (1), https://doi.org/10.1098/rspa.1927.0039 (primary text checked). Dirac starts with field Fourier modes and distinguishes free energy from the interaction term. Here the local arm and energy arise from a native construction; neither his physical radiation field, physical time nor his quantization premises are inferred from these drafts.
- Next: name the actual coupled word and its readout on a common carrier. Test whether any normalized combination of arm vacua is invariant and whether the corresponding energy is bounded below, including inlet and shared-complement modes. First prove a same-carrier gluing or obstruction, not global vacuum merely by analogy. No physical no-click, detector selection, Fock representation or QFT vacuum is claimed.

## Executed replay

Pinned Lean 4.35.0; both module elaborations exited 0 with no warnings. All 91 candidate-module declarations passed the native axiom allowlist. Checked 5,150 exact taper levels and 9,261 finite coefficient ledgers.
