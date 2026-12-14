## Statement and scope

CL-27 / P25, revised native attempt. Claim 9db4ba676498402986a4c50222a98522, base 87949e769cfafc995fab9a064a878d252e31e431. The operator pairing is the actual R249 block pairing on the named Ω-response, at every anchor and word of the fixed four- or eight-ary sector. The multiplication, if one is supplied, lives on a rational scalar plus a native balanced table: the table is a function on the existing `Child (r248Arity b)` with zero `FinSum.sumC`. The hypotheses are a two-sided unit, additivity in both arguments and multiplicativity of scalar-square plus actual completion energy. No associativity is assumed. The result is a rational obstruction, not a no-go theorem over real carriers or against other norms/units.

## Reuse and dependencies

Replaces the rejected, immutable candidate fe9bab34f3e84e7f9f62b9aaa6896b07 on CL-27. The review accepted the mathematics and rejected the Fin/Nat carrier leak. This attempt retains the proof strategy but replaces mathematical index/count/arithmetic infrastructure with `TreeN`, `Child`, `FinSum.sumC`, `Child.zeroOrShift`, `TreeZ`, and `QStar`. The actual scalar embedding is `TreeR.ofQ` and the table-to-response map is the existing `omegaFiniteSectorAmplitudeExtend` followed by `r249Block`. The R249 block formula is `r249_block_pair_same`. The parity descent reuses `LocalStar.FiveNonSquare`. Polynomial certificates use existing PolyId and kernel checking; Lean metaprogramming internals are not mathematical carriers. The six-dimensional certificate's bucketing now also uses unary paths, not Nat arithmetic.

## Derivation and countercheck

The native Walsh transform fixes the constant position and carries the remaining coordinates to the balanced table. Its transpose equals itself; its square is the arity times the identity, verified at four and eight. The normalization factor in R249 is \(1-1/q\); hence the transformed quadratic form is \(x_0^2+(q-1)\sum_{j>0}x_j^2\). The assumed composition remains on the original augmented native carrier; the Walsh chart is only an isometric change of basis used in the proof.

Polarization of the multiplicative identity yields a skew-adjoint left multiplication by the first transverse basis vector \(u\), scaled by \(p=q-1\). On the orthogonal complement of the unit and \(u\), its native matrix satisfies \(A^\top A=pI\). In arity four this is a two-dimensional skew matrix, which forces a rational square equal to 3. In arity eight the native six-child Pfaffian cofactor identity and quartic norm identity force \((\operatorname{pf}(A)/p)^2=p=7\). The quartic identity is checked as a polynomial, not accepted from numerical matrix samples. Squares are excluded by native integer residue and denominator descent. The fixed dimension is used only in the finite certificates, not to assert an obstruction for an arbitrary arity.

## Primary sources

Adolf Hurwitz, *Über die Komposition der quadratischen Formen von beliebig vielen Variablen*, Göttinger Nachrichten (1898), pp. 309–316, [original paper scan](https://www.cs.toronto.edu/~yuvalf/Hurwitz%20Ueber%20die%20Komposition%20der%20quadratischen%20Formen.pdf), opening equation (1) and the ensuing normalized sum-of-squares problem. The original addresses composition and allowed dimensions; our finite test is different: 4 and 8 are dimensionally allowed in the familiar sum-of-squares problem, but these particular rational Gram forms fail. No general Hurwitz classification is formalized here.

## Implementation and build evidence

- `NativeActualCarrier.lean` checks the native response parametrization is injective, computes its exact pairing and states the unit/additive/multiplicative hypotheses on that carrier. `NativeHadamardBridge.lean` checks the native isometry and transported product.
- `NativeCompositionCore.lean` produces the native skew matrix and its Gram; `NativeFourObstruction.lean`, `NativeSixPfaffian.lean`, `NativeSixObstruction.lean` and `ThreeSevenNonsquare.lean` implement the finite obstructions. `NativeCompositionObstruction.lean` gives `actual_four_native_no_composition` and `actual_eight_native_no_composition`.
- `build.log` records 909 registered dependency jobs, pinned Lean 4.35.0, exact source hashes and exit 0 for each of the nine isolated modules. A few draft-stage builds were stopped while replacing an unnecessarily expensive unary key; the final native bucket avoids that key and passed in a fresh temporary output directory. The separate `axioms.log` covers 103 public declarations, including both actual endpoints: only propext and Quot.sound. No full build or integration.
- `countercheck.log` independently checks 80 fixed Hadamard matrix entries, 12 balanced Gram diagonal entries and both residue cases with Python (not part of any Lean proof).

## Result and remaining obligations

Solved as an isolated corrected candidate. Both actual endpoints and their mathematical dependencies use native arity/child/table and intrinsic scalars, without Nat, Fin, Int or Rat in the mathematical sources. The only internal proof automation uses Lean expressions and the intrinsic PolyId checker. No new required child. Next: independent re-review of this revision; leave the earlier rejected attempt immutable.

## Integration and paper placement

Standalone candidate. Do not mix the rejected Fin-indexed attempt into the import graph. Independently validate the exact named R249 normalization and the two native obstruction endpoints before any integration. Place by P25 as an obstruction for a specified carrier and norm.
