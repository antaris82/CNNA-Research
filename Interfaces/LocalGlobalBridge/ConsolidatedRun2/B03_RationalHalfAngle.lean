import LocalStar.EvenCliffordClassification
import LocalStar.FiveNonSquare

open CSR CRing TField TOField

namespace LocalStar.Run2B03

open PolyId

private theorem twiceImaginarySquareCert :
    let f := FiveSq.fiveS PE.one
    let u := PE.var TreeN.zero
    let v := PE.var TreeN.one
    polyCheck (f * (u + v) + -(f * (u + -v))) (f * v + f * v) = true := by
  decide +kernel

private theorem fiveMinusThreeCert :
    polyCheck (FiveSq.fiveS PE.one * PE.one + -(PE.one + PE.one + PE.one))
      (PE.one + PE.one) = true := by
  decide +kernel

theorem unitSquareRealPartNotThreeFifths (x y : QStar) (unit : x*x + y*y = 𝟙) :
    FiveSq.fiveQ * (x*x + -(y*y)) ≠ 𝟙 + 𝟙 + 𝟙 := by
  intro realPart
  have twice : FiveSq.fiveQ * (x*x + y*y) + -(FiveSq.fiveQ * (x*x + -(y*y))) =
      FiveSq.fiveQ * (y*y) + FiveSq.fiveQ * (y*y) :=
    polyCheck_sound (lookup [x*x, y*y]) twiceImaginarySquareCert
  have reduce : FiveSq.fiveQ * 𝟙 + -(𝟙 + 𝟙 + 𝟙 : QStar) = 𝟙 + 𝟙 :=
    polyCheck_sound (lookup ([] : List QStar)) fiveMinusThreeCert
  rw [unit, realPart, reduce] at twice
  have norm : FiveSq.fiveQ * (y*y) = 𝟙 := Cliff.dbl_cancel twice.symm
  apply FiveSq.five_not_square (FiveSq.fiveQ * y)
  calc
    (FiveSq.fiveQ * y) * (FiveSq.fiveQ * y) = FiveSq.fiveQ * (FiveSq.fiveQ * (y*y)) := by
      simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = FiveSq.fiveQ := by rw [norm, mul_one]

end LocalStar.Run2B03

#print axioms LocalStar.Run2B03.unitSquareRealPartNotThreeFifths
