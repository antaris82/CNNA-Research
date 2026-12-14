## Statement and scope

CL-27 / P25, revised native attempt. Claim 0c2093a1c86b4e9ca9b371447ed5d1ee, base b033ca6d34da5441f37d35e502c0853281900fe8; append-only reservation 7da5fcdd9b1ad688b1db770f94627c9b76a9177a. The operator pairing is the actual R249 block pairing on the named Ω-response, at every anchor and word of the fixed four- or eight-ary sector. The multiplication, if one is supplied, lives on a rational scalar plus a native balanced table: the table is a function on the existing `Child (r248Arity b)` with zero `FinSum.sumC`. The hypotheses are a two-sided unit, additivity in both arguments and multiplicativity of scalar-square plus actual completion energy. No associativity is assumed. The result is a rational obstruction, not a no-go theorem over real carriers or against other norms/units.

## Reuse and dependencies

Supersedes, without modifying, sealed candidate 9db4ba676498402986a4c50222a98522. The countercheck c39a6f1e72c749b7995a5108b1e6cf48 found no mathematical counterexample; it identified duplicate generic matrix operations. The native carrier correction from the preceding revision remains in force:  `TreeN`, `Child`, `FinSum.sumC`, `Child.zeroOrShift`, `TreeZ`, and `QStar`. The actual scalar embedding is `TreeR.ofQ` and the table-to-response map is the existing `omegaFiniteSectorAmplitudeExtend` followed by `r249Block`. The R249 block formula is `r249_block_pair_same`. The parity descent reuses `LocalStar.FiveNonSquare`. Polynomial certificates use existing PolyId and kernel checking; Lean metaprogramming internals are not mathematical carriers. The six-dimensional certificate's bucketing now also uses unary paths, not Nat arithmetic.

The Pfaffian, Gram and Walsh certificates use the production carrier `LocalStar.COp` from LongTrans and the ordinary `LocalStar.FullLie.mulC` and `smulC` from ResponseFullLieTransport. The scaled identity is definitionally `FullLie.smulC a FullLie.idC`. Its entry calculation uses the existing finite delta laws; its left/right product proofs are direct applications of the existing scalar and identity laws. The six-dimensional Gram computation uses `FullLie.mulC_assoc` directly. There is no candidate matrix type, multiplication, scalar multiplication, or generic associativity proof. The Walsh action also uses the existing `LocalStar.cact` and its linearity lemmas; the pairing and coordinate direction reuse `ChildModule.dot` and `FinSum.delta`. Only the problem-specific Pfaffian formulas and their identities remain bespoke. This requires neither a new import layer nor changes to production code.

## Derivation and countercheck

The native Walsh transform fixes the constant position and carries the remaining coordinates to the balanced table. Its transpose equals itself; its square is the arity times the identity, verified at four and eight. The normalization factor in R249 is \(1-1/q\); hence the transformed quadratic form is \(x_0^2+(q-1)\sum_{j>0}x_j^2\). The assumed composition remains on the original augmented native carrier; the Walsh chart is only an isometric change of basis used in the proof.

Polarization of the multiplicative identity yields a skew-adjoint left multiplication by the first transverse basis vector \(u\), scaled by \(p=q-1\). On the orthogonal complement of the unit and \(u\), its native matrix satisfies \(A^\top A=pI\). In arity four this is a two-dimensional skew matrix, which forces a rational square equal to 3. In arity eight the native six-child Pfaffian cofactor identity and quartic norm identity force \((\operatorname{pf}(A)/p)^2=p=7\). The quartic identity is checked as a polynomial, not accepted from numerical matrix samples. Squares are excluded by native integer residue and denominator descent. The fixed dimension is used only in the finite certificates, not to assert an obstruction for an arbitrary arity.

## Primary sources

Adolf Hurwitz, *Über die Komposition der quadratischen Formen von beliebig vielen Variablen*, Göttinger Nachrichten (1898), pp. 309–316, [original paper scan](https://www.cs.toronto.edu/~yuvalf/Hurwitz%20Ueber%20die%20Komposition%20der%20quadratischen%20Formen.pdf), opening equation (1) and the ensuing normalized sum-of-squares problem, rechecked in the indexed original reprint. The original addresses composition and allowed dimensions; our finite test is different: 4 and 8 are dimensionally allowed in the familiar sum-of-squares problem, but these particular rational Gram forms fail. No general Hurwitz classification is formalized here.

## Implementation and build evidence

- `NativeActualCarrier.lean` checks the native response parametrization is injective, computes its exact pairing and states the unit/additive/multiplicative hypotheses on that carrier. `NativeHadamardBridge.lean` checks the native isometry and transported product.
- `NativeCompositionCore.lean` produces the native skew matrix and its Gram; `NativeFourObstruction.lean`, `NativeSixPfaffian.lean`, `NativeSixObstruction.lean` and `ThreeSevenNonsquare.lean` implement the finite obstructions. `NativeCompositionObstruction.lean` gives `actual_four_native_no_composition` and `actual_eight_native_no_composition`.
- See the new build log, dependency log, axiom log and validation manifest for this revision's pinned, isolated replay. The first draft check identified a missing direct import for ChildModule.dot and deprecated if lemmas; those were replaced with the proper import and ite lemmas. Draft matrix Gram comparison required the explicit scaled-identity entry lemma; the revised calculation uses it. Final targeted build: 928 jobs, exit 0. All nine isolated Lean 4.35.0 modules compiled without diagnostics. Axiom probe: 99 candidate and eleven reused declarations, including both actual endpoints; only propext and Quot.sound. No full build or integration.
- `countercheck.log` independently checks 80 fixed Hadamard matrix entries, 12 balanced Gram diagonal entries and both residue cases with Python (not part of any Lean proof).

## Result and remaining obligations

Solved as an isolated corrected candidate. Both actual endpoints use native arity/child/table and intrinsic mathematical scalars, without Nat, Fin, Int or Rat as mathematical carriers. The only internal proof automation uses Lean expressions and the intrinsic PolyId checker. No new required child. Next: independent re-review of this revision; leave the earlier rejected attempt immutable.

## Integration and paper placement

Standalone candidate. Do not mix the rejected Fin-indexed attempt into the import graph. Independently validate the exact named R249 normalization and the two native obstruction endpoints before any integration. Place by P25 as an obstruction for a specified carrier and norm.
