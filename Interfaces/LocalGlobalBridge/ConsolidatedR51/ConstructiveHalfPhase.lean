import Rootless_Global.G317InfiniteTrackedExample
import Rootless_Global.G637HaarRotationCoordinates
import LocalStar.PolyIdentity
import LocalStar.QuadraticOmega

open CSR CRing TField TOField TreeR LocalStar.PolyId

namespace LocalStar.Rootless

/-- `1/√5 = √5 · (1/5)`: an explicit element of the project reals, no choice of an inverse needed. -/
def r51HalfScalar : TreeR QStar := omegaSqrtFiveReal * TreeR.ofQ (TField.inv FiveSq.fiveQ)

def r51HalfPhase : r173RotationCoord :=
  (r51HalfScalar + r51HalfScalar, r51HalfScalar)

private theorem r51_square_swap_cert :
    let x := PE.var TreeN.zero
    let y := PE.var TreeN.one
    polyCheck ((x*x)*(y*y)) ((x*y)*(x*y)) = true := by
  decide +kernel

private theorem r51_five_norm_cert :
    let x := PE.var TreeN.zero
    polyCheck ((x+x)*(x+x)+x*x) (FiveSq.fiveS PE.one*(x*x)) = true := by
  decide +kernel

private theorem r51_phase_real_cert :
    let x := PE.var TreeN.zero
    polyCheck ((x+x)*(x+x)+-(x*x)) (x*x+x*x+x*x) = true := by
  decide +kernel

private theorem r51_phase_imag_cert :
    let x := PE.var TreeN.zero
    polyCheck (x*(x+x)+(x+x)*x) ((x*x+x*x)+(x*x+x*x)) = true := by
  decide +kernel

private theorem r51_scalar_reorder_cert :
    let a := PE.var TreeN.zero
    let q := PE.var TreeN.one
    let r := PE.var TreeN.two
    polyCheck (a*((r*q)*(r*q))) ((a*q)*((r*r)*q)) = true := by
  decide +kernel

theorem r51_half_scalar_five :
    TreeR.ofQ FiveSq.fiveQ * (r51HalfScalar * r51HalfScalar) = 𝟙 := by
  unfold r51HalfScalar
  have e1 : TreeR.ofQ FiveSq.fiveQ *
      ((omegaSqrtFiveReal * TreeR.ofQ (TField.inv FiveSq.fiveQ)) *
        (omegaSqrtFiveReal * TreeR.ofQ (TField.inv FiveSq.fiveQ))) =
      (TreeR.ofQ FiveSq.fiveQ * TreeR.ofQ (TField.inv FiveSq.fiveQ)) *
        ((omegaSqrtFiveReal * omegaSqrtFiveReal) * TreeR.ofQ (TField.inv FiveSq.fiveQ)) :=
    polyCheck_sound (lookup [TreeR.ofQ FiveSq.fiveQ,
      TreeR.ofQ (TField.inv FiveSq.fiveQ), omegaSqrtFiveReal]) r51_scalar_reorder_cert
  rw [e1, omegaSqrtFiveReal_square, ← TreeR.ofQ_mul, ← TreeR.ofQ_mul,
    TField.mul_inv_cancel _ LocalStar.Cliff.fiveQ_ne_zero, one_mul, TreeR.ofQ_one]

private theorem r51_five_real :
    TreeR.ofQ FiveSq.fiveQ = FiveSq.fiveS (𝟙 : TreeR QStar) := by
  unfold FiveSq.fiveQ FiveSq.fiveS
  simp only [TreeR.ofQ_add, TreeR.ofQ_one]

theorem r51_half_phase_unit : r173RotationUnit r51HalfPhase := by
  change (r51HalfScalar+r51HalfScalar)*(r51HalfScalar+r51HalfScalar)+
    r51HalfScalar*r51HalfScalar = 𝟙
  have hnorm :
      (r51HalfScalar+r51HalfScalar)*(r51HalfScalar+r51HalfScalar)+
        r51HalfScalar*r51HalfScalar =
      FiveSq.fiveS (𝟙 : TreeR QStar)*(r51HalfScalar*r51HalfScalar) :=
    polyCheck_sound (lookup [r51HalfScalar]) r51_five_norm_cert
  rw [← r51_five_real] at hnorm
  exact hnorm.trans r51_half_scalar_five

theorem r51_half_phase_squared_coordinates :
    r173RotationMul r51HalfPhase r51HalfPhase =
      (r51HalfScalar*r51HalfScalar + r51HalfScalar*r51HalfScalar +
        r51HalfScalar*r51HalfScalar,
       (r51HalfScalar*r51HalfScalar + r51HalfScalar*r51HalfScalar) +
        (r51HalfScalar*r51HalfScalar + r51HalfScalar*r51HalfScalar)) := by
  apply Prod.ext
  · change (r51HalfScalar+r51HalfScalar)*(r51HalfScalar+r51HalfScalar)+
      -(r51HalfScalar*r51HalfScalar) = _
    exact polyCheck_sound (lookup [r51HalfScalar]) r51_phase_real_cert
  · change r51HalfScalar*(r51HalfScalar+r51HalfScalar)+
      (r51HalfScalar+r51HalfScalar)*r51HalfScalar = _
    exact polyCheck_sound (lookup [r51HalfScalar]) r51_phase_imag_cert

private theorem r51_three_cert :
    let a := PE.var TreeN.zero
    let x := PE.var TreeN.one
    polyCheck (a*(x+x+x)) (a*x+a*x+a*x) = true := by
  decide +kernel

private theorem r51_four_cert :
    let a := PE.var TreeN.zero
    let x := PE.var TreeN.one
    polyCheck (a*((x+x)+(x+x))) ((a*x+a*x)+(a*x+a*x)) = true := by
  decide +kernel

/-- Identification with the rational target: `5·h² = (3, 4)`, i.e. `h² = (3/5, 4/5)`. -/
theorem r51_half_phase_square_target :
    TreeR.ofQ FiveSq.fiveQ * (r173RotationMul r51HalfPhase r51HalfPhase).1 = 𝟙 + 𝟙 + 𝟙 ∧
    TreeR.ofQ FiveSq.fiveQ * (r173RotationMul r51HalfPhase r51HalfPhase).2 =
      (𝟙 + 𝟙) + (𝟙 + 𝟙) := by
  rw [r51_half_phase_squared_coordinates]
  constructor
  · have e : TreeR.ofQ FiveSq.fiveQ * ((r51HalfScalar * r51HalfScalar) +
        (r51HalfScalar * r51HalfScalar) + (r51HalfScalar * r51HalfScalar)) =
        TreeR.ofQ FiveSq.fiveQ * (r51HalfScalar * r51HalfScalar) +
        TreeR.ofQ FiveSq.fiveQ * (r51HalfScalar * r51HalfScalar) +
        TreeR.ofQ FiveSq.fiveQ * (r51HalfScalar * r51HalfScalar) :=
      polyCheck_sound (lookup [TreeR.ofQ FiveSq.fiveQ, r51HalfScalar * r51HalfScalar])
        r51_three_cert
    exact e.trans (by rw [r51_half_scalar_five])
  · have e : TreeR.ofQ FiveSq.fiveQ * (((r51HalfScalar * r51HalfScalar) +
        (r51HalfScalar * r51HalfScalar)) + ((r51HalfScalar * r51HalfScalar) +
        (r51HalfScalar * r51HalfScalar))) =
        (TreeR.ofQ FiveSq.fiveQ * (r51HalfScalar * r51HalfScalar) +
          TreeR.ofQ FiveSq.fiveQ * (r51HalfScalar * r51HalfScalar)) +
        (TreeR.ofQ FiveSq.fiveQ * (r51HalfScalar * r51HalfScalar) +
          TreeR.ofQ FiveSq.fiveQ * (r51HalfScalar * r51HalfScalar)) :=
      polyCheck_sound (lookup [TreeR.ofQ FiveSq.fiveQ, r51HalfScalar * r51HalfScalar])
        r51_four_cert
    exact e.trans (by rw [r51_half_scalar_five])

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r51_half_phase_square_target
#print axioms LocalStar.Rootless.r51_half_scalar_five
#print axioms LocalStar.Rootless.r51_half_phase_unit
#print axioms LocalStar.Rootless.r51_half_phase_squared_coordinates
