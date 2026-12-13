import Phase3_0094.AdaptiveGreenBudget

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

def p3cvAdaptiveQuadraticInformation {q : TreeN} {w : Word (Child q)} (T : OmegaCylinderDatum q w) : QStar :=
  p3crCellSquare w + -p3crAdaptiveCollision T

theorem p3cv_green_information_balance {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    {w : Word (Child q)} (T : OmegaCylinderDatum q w) :
    p3crAdaptiveGreenGain hq T = natCast q * p3cvAdaptiveQuadraticInformation T := by
  unfold p3cvAdaptiveQuadraticInformation
  rw [left_distrib,mul_neg,← p3cr_adaptive_green_balance hq T,add_assoc,add_neg_cancel,add_zero]

theorem p3cv_green_root_information {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (T : OmegaCylinderDatum q []) :
    p3crAdaptiveGreenGain hq T = natCast q * (𝟙 + -p3crAdaptiveCollision T) := by
  rw [p3cv_green_information_balance]
  unfold p3cvAdaptiveQuadraticInformation p3crCellSquare
  change natCast q * (inv (𝟙 : QStar)*inv 𝟙 + -p3crAdaptiveCollision T) = _
  rw [inv_one,one_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cvAdaptiveQuadraticInformation
#print axioms LocalStar.Rootless.p3cv_green_information_balance
#print axioms LocalStar.Rootless.p3cv_green_root_information
