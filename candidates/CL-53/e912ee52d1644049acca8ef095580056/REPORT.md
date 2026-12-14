## Statement and scope

CL-53 / P62. Native Lean 4.35.0. Claim base e9eef2f2fd805432957ca74459a0c28b26f8f385; reservation 3edb3e097cbfec35289f35a981b5dd5067d6a60d. At an arbitrary named Ω anchor write \(P=P_a\), \(D=P_d\), and \(U=(2P-I)(2D-I)\), the actual G564 Response step. Its inverse is the step with the cuts exchanged. Write \(E(x)=\langle x,x\rangle\) for the existing completion energy. With the **initial** hypothesis \(Px=x\), the candidate proves
\[
  (I-P)Ux=2[P,D]x,\qquad
  \Delta= E(x)-E(PUx)=E((I-P)Ux)=4E([P,D]x),\qquad
  E(Ux-U^{-1}x)=4\Delta .
\]
The complete reversal difference equals twice the exterior output, so the two orders give exactly the same regional vector on this initial class. Moreover zero leakage is equivalent to equality of the two full outputs for that input. The energy split alone does not require the initial projection hypothesis. In the identical-cuts test, \(U=I\) and a vector already dark at the common cut loses its entire energy in the compressed readout; the candidate constructs such a strict dark input from an actual path-mode leak, showing why the latter energy split is not by itself a commutator statement.

For each strict actual R249 path-mode pair (nonempty word and strictly increasing arity parameters), the defect on the real-scaled mode \(tx_0\) is \(\gamma t^2\), with \(\gamma=\Delta(x_0)>0\) and the existing formula \(\gamma=4\lambda(1-\lambda)E(x_0)\). Exact leakage zero is equivalent to \(t=0\). Strictly positive leakage is equivalent to constructive apartness \(t\#0\), not to negated equality without an additional premise. Rational amplitudes admit a pointwise constructive zero/positive alternative. For the completed-real family, universal zero versus not-zero is equivalent to WLPO, not-zero implies positive is equivalent to Markov's principle, and universal zero versus positive is equivalent to LPO. The last equivalence extends to exact zero-versus-positive for all initially regional states at a fixed Ω anchor with the exhibited active pair. The two predicates also agree with those of the previously formalized calibrated DRP record on the same real amplitude; this is not equality of records, normalization, or event statistics.

## Reuse and dependencies

The proof composes G563/G564 reflection and antisymmetry, G554 scalar pairing, G569/G570 angle modes and actual R249 eta modes, with `Phase3_0001.Reduction.p3_projection_energy_split` (namespace LocalStar.Rootless), `p3_sector_mode_defect` and `p3_path_strict_loss`. Existing `GenesisFoilAutonomy.ff_foil_residual_commutator_pair` is an angle-mode comparison; the new geometric identity is on every vector fixed by the actual projection. `GenesisDRPRecordLogic` and `FoilDecisionTransfer` calibrate record and tap predicates, respectively. Their square and WLPO helper lemmas are private, so the isolated proof uses the public TreeR gap, LPO and Markov interfaces and the public record predicates. The source search and P62 report found no general composed leakage endpoint supplying these identities on arbitrary initially regional vectors. Nothing in production was edited.

## Derivation and countercheck

Subtracting the energy of the projected output in the native Pythagorean split leaves the exterior energy, since \(U\) preserves the full energy. For the vector identity, \(P(2P-I)=P\), so the exterior part is the difference of the two projections of the intermediate reflected state. Expand both pairings using G563; self-adjointness moves the outer projection across the pairing and \(Px=x\) cancels the surviving input terms. The difference is \(2(PDx-DPx)\). G564 antisymmetry gives the order-reversal vector \(4[P,D]x\), and scaling the squared energy gives the factor \(4\) relative to \(\Delta\). The identical-cuts test separates initial exterior energy from generated exterior energy.

Projection linearity transports the angle eigen-equation under arbitrary real scaling. Then the existing exact gain and strict positivity apply. Zero is treated using tightness and multiplication's nonzero implication; strict positivity uses multiplicative apartness and the nonnegativity from the actual exterior energy. An independent rational plane calculation checked 676 parameter/amplitude cases and the identical-cut exterior boundary. This only checks the algebraic sign and constants, not the native Ω carrier. On Boolean streams the WLPO calibration uses the existing Markov real / regular gap tests; no reverse implication from \(t\ne0\) to \(t\#0\) is assumed. The proof quantifies over real amplitudes, not over a discrete rational subset. Equality of zero and strict-positive predicates with the DRP record does not ensure a physical click.

## Primary sources

- P. R. Halmos, *Two Subspaces*, Trans. AMS 144 (1969), 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5), [publisher PDF](https://www.ams.org/tran/1969-144-00/S0002-9947-1969-0251519-5/S0002-9947-1969-0251519-5.pdf). Theorem 2 gives the generic-position block form of two orthogonal projections; here the identity is proved directly on the native carrier without a generic-position assumption or use of the classical decomposition.
- H. Ishihara, *Reverse Mathematics in Bishop's Constructive Mathematics*, Philosophia Scientiae CS 6 (2006), 43–59, [DOI](https://doi.org/10.4000/philosophiascientiae.406), [paper](https://journals.openedition.org/philosophiascientiae/pdf/406), definitions of WLPO, LPO and MP and the relation between them in the Survey of CRM. These are comparison principles; the new work is the native realization by an actual response compression, not the discovery of the principles.

## Implementation and build evidence

Three isolated modules, `C53Leakage.lean`, `C53Decisions.lean`, `C53RecordBridge.lean`. Source bytes, commands, dependency and replay status are recorded in `build.log`, public axiom probes in `axioms.log`. No `Nat`, `Fin`, `Int`, `Rat`, Mathlib, classical choice, `native_decide`, `sorry`, or raised evaluator budgets in these modules. The registered dependency build completed 1092 jobs; all three isolated modules exit 0 without candidate warnings and 27 public axiom probes use at most propext and Quot.sound. No full-project build or host acceptance is asserted.

## Result and remaining obligations

Candidate ready for independent review, not integrated. No new required sub-obligation. This is not a no-go theorem for certified positive thresholds, and does not derive classical decidability, spontaneous selection, randomness, or a stationary detector law. \(\Delta=0\) is an exact proposition, not an observable detector's finite-resolution estimate.

## Integration and paper placement

Consider placing the native geometry next to the named completion's response reductions and its logical consequences by the existing record and tap calibrations. Record as P62 with exact initial regionality and nonempty strict-coupling mode assumptions. The result is a constructive calibration of mathematical predicates, not an event interpretation.

