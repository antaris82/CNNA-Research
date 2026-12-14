## Statement and scope

CL-60 (P71, DOT:F091 and DOT:F105), base commit 206b3a4e152397dbeb560085c012657325422e84, Lean 4.35.0. On the actual intrinsic finite child-coordinate carrier, for any positive unary arity b and m ≥ b, let I be zero-padding, P the longitudinal projector, and s the coefficient sum. The exact squared coordinate defect of P_m I x − I P_b x is s²(1/b − 1/m). Over the native ordered field it is at most (1 − b/m) times the squared input norm; the uniform vector attains equality and has squared norm b. For m = b+1 the squared factor is exactly 1/(b+1). For m>b, the projectors commute on x under padding exactly when s=0. When m=b they commute on every x. The finite-support sum kernel consists exactly of padded finite transverse vectors, and its finite-support pairing annihilator is zero.

## Reuse and dependencies

The existing ChildModule.projL/projS and dot_split give the finite longitudinal/transverse decomposition. OmegaModule.padSucc and its transverse preservation are retained: padTo_succ is definitional, not a parallel convention. sumUpTo_indep/sumUpTo_pad identify the same coefficient sum regardless of support bound. tvO_span already supplies a basis; the added finite_annihilator uses actual differences of coordinate unit vectors to show the annihilator is trivial. Longitudinal.allOnes_not_finSupp and padSucc_u_not_inL were already known and are not restated as new results. CROSS_REVIEW.md records the analytical formulas; repository searches found no existing endpoints for the exact defect and bound.

## Derivation and countercheck

Padding preserves the coordinate pairing and sum. Projection also preserves the sum, so P_m I P_b x = P_m I x. The defect is therefore the negative transverse component of I P_b x. Pythagoras and the square of a uniform vector give the exact identity. Factoring it through the squared norm of P_b x gives the optimal ordered-field bound and equality on u_b. Evaluating at the first padded coordinate proves necessity of the zero-sum condition for a strict extension. If a finitely supported f annihilates each finite transverse test, e_j−e_0 forces f(j)=f(0); a support bound then forces that common value to vanish.

The native correction theorem obtains a zero-sum finite vector by subtracting the uniform mean s/m on all m coordinates, with squared correction s²/m. It does not claim that the original coordinates remain untouched. As a classical analytical check, this correction tends to zero in coordinate ℓ²; in coordinate ℓ¹ it always costs |s|. This distinguishes the two topologies without treating them as the project's actual global Response completion. The finite arithmetic was also independently checked by exact rational enumeration, including equal arities and zero sums.

## Primary sources

Friedrich Riesz, “Untersuchungen über Systeme integrierbarer Funktionen,” Math. Ann. 69 (1910), 449–497, [DOI 10.1007/BF01457637](https://doi.org/10.1007/BF01457637). Checked the [original](https://real.mtak.hu/214052/1/Riesz_14_Math_Annalen_1910_449-497.pdf), p. 449: §§3–4 concern function classes and approximation, and §6 compares convergence with respect to the exponent p. This is context for distinguishing norm topologies, not a proof of the coordinate padding identity or a source for the native carrier. No novelty claim.

## Implementation and build evidence

PaddingDefect.lean imports three existing native modules and changes no registered source. It is checked directly by lake env lean; see build.log and all eighteen endpoint probes in axioms.log. Early drafts had a malformed rewrite, an unsupported convenience tactic and missing type annotations on polymorphic intermediate scalars. The final candidate uses explicit native identities; only Quot.sound occurs, and two probes are axiom-free.

## Result and remaining obligations

Candidate solves the native finite projection and finite-support kernel obligation, including the sharp bound and the finite correction used by the analytical comparison. The optional classical completion theorems are not formalized in this candidate. No identification with the Omega edge-energy carrier or physical longitudinal direction is asserted. No new required child obligation was found.

## Integration and paper placement

Register as a native coordinate result after the existing projection and support modules. Record the finite identities under P71 and keep the separate classical topology discussion analytical unless it is independently formalized. The result belongs to the coordinate-carrier discussion, not to the named Response completion claims.
