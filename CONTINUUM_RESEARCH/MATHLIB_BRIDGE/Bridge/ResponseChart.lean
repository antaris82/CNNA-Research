import Bridge.RealEvaluation
import Phase3_0125.MarkedChart
import Kinematics.Task9SpinFactor
import Dynamics.NullSectorTask01.Basic

namespace CNNAComparison
open LocalStar LocalStar.Rootless
open CSR CRing
noncomputable section

abbrev Coordinates := R175Coordinates

def spinCoordinates (x : Coordinates) : Task9.Spin :=
  (realValue x.y1, ![realValue x.y2,realValue x.y3,realValue x.y4])

def dynamicsCoordinates (x : Coordinates) : NullSectorTask01.Vec4 :=
  (realValue x.y1,realValue x.y2,realValue x.y3,realValue x.y4)

def spinInput (x : Task9.Spin) : Coordinates :=
  ⟨realInput x.1,realInput (x.2 0),realInput (x.2 1),realInput (x.2 2)⟩

theorem spinCoordinates_input (x : Task9.Spin) : spinCoordinates (spinInput x) = x := by
  apply Prod.ext
  · exact realInput_spec _
  · funext i
    fin_cases i
    · change realValue (realInput (x.2 0)) = x.2 0
      exact realInput_spec _
    · change realValue (realInput (x.2 1)) = x.2 1
      exact realInput_spec _
    · change realValue (realInput (x.2 2)) = x.2 2
      exact realInput_spec _

def chartPair (x y : Coordinates) : TreeRStar :=
  (x.y1*y.y1+x.y2*y.y2)+(x.y3*y.y3+x.y4*y.y4)

def chartSignedPair (x y : Coordinates) : TreeRStar :=
  (x.y1*y.y1 + -(x.y2*y.y2)) + (-(x.y3*y.y3) + -(x.y4*y.y4))

theorem responsePair (o : OmegaNode TreeN.zero) (F : R175Frame o) (x y : Coordinates) :
    omegaHaarCompletion_pair o (r175Embed o F x) (r175Embed o F y) = chartPair x y := by
  exact p3ea_chart_pair o F x y

theorem responseSignedPair (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x y : Coordinates) :
    r176TwistedPair o (r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one))
      (r175Embed o (p3fFrame4 o b c ρ) x) (r175Embed o (p3fFrame4 o b c ρ) y) = chartSignedPair x y := by
  exact p3ea_increment_signed_pair o b c ρ x y

theorem spin_signed (x y : Coordinates) : realValue (chartSignedPair x y) = Task9.BS (spinCoordinates x) (spinCoordinates y) := by
  rw [Task9.BS_eq]
  change realValue (chartSignedPair x y) = realValue x.y1 * realValue y.y1 -
    (realValue x.y2 * realValue y.y2 + realValue x.y3 * realValue y.y3 +
      realValue x.y4 * realValue y.y4)
  simp only [chartSignedPair,real_add,real_mul,real_neg]
  ring

theorem dynamics_signed (x : Coordinates) : realValue (chartSignedPair x x) = NullSectorTask01.Q4 (dynamicsCoordinates x) := by
  unfold chartSignedPair dynamicsCoordinates NullSectorTask01.Q4
  simp only [real_add,real_mul,real_neg]
  ring

theorem actual_spin_form (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x y : Coordinates) :
    realValue (r176TwistedPair o (r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one))
      (r175Embed o (p3fFrame4 o b c ρ) x) (r175Embed o (p3fFrame4 o b c ρ) y)) =
      Task9.BS (spinCoordinates x) (spinCoordinates y) := by
  rw [responseSignedPair,spin_signed]

theorem actual_dynamics_form (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x : Coordinates) :
    realValue (r176TwistedPair o (r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one))
      (r175Embed o (p3fFrame4 o b c ρ) x) (r175Embed o (p3fFrame4 o b c ρ) x)) =
      NullSectorTask01.Q4 (dynamicsCoordinates x) := by
  rw [responseSignedPair,dynamics_signed]


def spatialPart (x : Coordinates) : Coordinates := ⟨𝟘,x.y2,x.y3,x.y4⟩

def responseSpinProduct (o : OmegaNode TreeN.zero) (F : R175Frame o)
    (x y : Coordinates) : Coordinates :=
  ⟨x.y1*y.y1+omegaHaarCompletion_pair o (r175Embed o F (spatialPart x)) (r175Embed o F (spatialPart y)),
   x.y1*y.y2+y.y1*x.y2,x.y1*y.y3+y.y1*x.y3,x.y1*y.y4+y.y1*x.y4⟩

theorem responseSpinProduct_eval (o : OmegaNode TreeN.zero) (F : R175Frame o)
    (x y : Coordinates) : spinCoordinates (responseSpinProduct o F x y) =
      Task9.sJ (spinCoordinates x) (spinCoordinates y) := by
  apply Prod.ext
  · change realValue (x.y1*y.y1 +
        omegaHaarCompletion_pair o (r175Embed o F (spatialPart x)) (r175Embed o F (spatialPart y))) =
      realValue x.y1 * realValue y.y1 +
        (realValue x.y2 * realValue y.y2 + realValue x.y3 * realValue y.y3 +
          realValue x.y4 * realValue y.y4)
    rw [real_add,responsePair]
    simp only [chartPair,spatialPart,real_add,real_mul,real_zero]
    ring
  · funext i
    fin_cases i <;> simp [responseSpinProduct,spinCoordinates,Task9.sJ,real_add,real_mul,smul_eq_mul]


end
end CNNAComparison

#print axioms CNNAComparison.actual_spin_form
#print axioms CNNAComparison.actual_dynamics_form
#print axioms CNNAComparison.responseSpinProduct_eval
