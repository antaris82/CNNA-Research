import Bridge.RealEvaluation

namespace CNNAComparison
open CSR CRing
noncomputable section

def integerOut (z : TreeZ) : ℤ := (count z.pos : ℤ) - (count z.neg : ℤ)

theorem integerOut_coe (z : TreeZ) : (integerOut z : ℝ) = integerValue z := by
  unfold integerOut integerValue
  push_cast
  rfl

theorem integerOut_input (n : ℤ) : integerOut (integerInput n) = n := by
  exact_mod_cast ((integerOut_coe _).trans (integerInput_spec n))

theorem integerInput_out (z : TreeZ) : integerInput (integerOut z) = z := by
  exact integer_injective ((integerInput_spec _).trans (integerOut_coe z))

def rationalOutFrac (f : Frac) : ℚ := (integerOut f.num : ℚ) / (count f.den : ℚ)

theorem rationalOutFrac_coe (f : Frac) : (rationalOutFrac f : ℝ) = fractionValue f := by
  unfold rationalOutFrac fractionValue
  push_cast
  rw [integerOut_coe]

def rationalOut : QStar → ℚ := Quot.lift (fun t => rationalOutFrac (TriplePath.toFrac t)) (by
  intro f g h
  have he := (rationalOutFrac_coe (TriplePath.toFrac f)).trans
    ((fraction_equiv (TriplePath.toFrac f) (TriplePath.toFrac g) ((TriplePath.rel_iff_eqv f g) ▸ h)).trans (rationalOutFrac_coe (TriplePath.toFrac g)).symm)
  exact_mod_cast he)

theorem rationalOut_coe (q : QStar) : (rationalOut q : ℝ) = rationalValue q := by
  induction q using TreeQ.ind_ofF with
  | h f =>
    rw [rational_ofF]
    change (rationalOutFrac (TriplePath.toFrac (TriplePath.ofFrac f)) : ℝ) = fractionValue f
    rw [TriplePath.toFrac_ofFrac,rationalOutFrac_coe]

theorem rationalOut_input (q : ℚ) : rationalOut (rationalInput q) = q := by
  exact_mod_cast ((rationalOut_coe _).trans (rationalInput_spec q))

theorem rationalInput_out (q : QStar) : rationalInput (rationalOut q) = q := by
  exact rational_injective ((rationalInput_spec _).trans (rationalOut_coe q))

theorem rationalOut_add (p q : QStar) : rationalOut (p+q) = rationalOut p + rationalOut q := by
  have h := (rationalOut_coe (p+q)).trans ((rational_add p q).trans
    (congrArg₂ (fun x y : ℝ => x+y) (rationalOut_coe p).symm (rationalOut_coe q).symm))
  exact_mod_cast h

theorem rationalOut_mul (p q : QStar) : rationalOut (p*q) = rationalOut p * rationalOut q := by
  have h := (rationalOut_coe (p*q)).trans ((rational_mul p q).trans
    (congrArg₂ (fun x y : ℝ => x*y) (rationalOut_coe p).symm (rationalOut_coe q).symm))
  exact_mod_cast h

theorem rationalOut_le (p q : QStar) : p ≤ q ↔ rationalOut p ≤ rationalOut q := by
  rw [rational_le,← rationalOut_coe p,← rationalOut_coe q]
  exact_mod_cast (Iff.rfl : ((rationalOut p : ℝ) ≤ (rationalOut q : ℝ)) ↔ _)

end
end CNNAComparison
#print axioms CNNAComparison.integerOut_input
#print axioms CNNAComparison.integerInput_out
#print axioms CNNAComparison.rationalOut_input
#print axioms CNNAComparison.rationalInput_out
#print axioms CNNAComparison.rationalOut_add
#print axioms CNNAComparison.rationalOut_mul
#print axioms CNNAComparison.rationalOut_le
