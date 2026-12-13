import Bridge.RealEvaluation
import Phase3_0125.MarkedChart

namespace CNNAComparison
open LocalStar LocalStar.Rootless Energy CSR CRing TField TOField
noncomputable section

abbrev ClassicalFrame := ℝ × ℝ × ℝ × ℝ

def frameEquiv : R175Coordinates ≃ ClassicalFrame where
  toFun x := (realValue x.y1,realValue x.y2,realValue x.y3,realValue x.y4)
  invFun x := ⟨realInput x.1,realInput x.2.1,realInput x.2.2.1,realInput x.2.2.2⟩
  left_inv x := Cliff.v4_ext (realEquiv.left_inv x.y1) (realEquiv.left_inv x.y2)
    (realEquiv.left_inv x.y3) (realEquiv.left_inv x.y4)
  right_inv _x := Prod.ext (realInput_spec _) (Prod.ext (realInput_spec _)
    (Prod.ext (realInput_spec _) (realInput_spec _)))

def euclidean (x y : ClassicalFrame) : ℝ :=
  (x.1*y.1+x.2.1*y.2.1)+(x.2.2.1*y.2.2.1+x.2.2.2*y.2.2.2)

def signed (x y : ClassicalFrame) : ℝ :=
  (x.1*y.1-x.2.1*y.2.1)-(x.2.2.1*y.2.2.1+x.2.2.2*y.2.2.2)

theorem frame_pair (o : OmegaNode TreeN.zero) (F : R175Frame o) (x y : R175Coordinates) :
    realValue (omegaHaarCompletion_pair o (r175Embed o F x) (r175Embed o F y)) =
      euclidean (frameEquiv x) (frameEquiv y) := by
  rw [p3ea_chart_pair]
  simp only [euclidean,frameEquiv,Equiv.coe_fn_mk,real_add,real_mul]

theorem frame_signed (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x y : R175Coordinates) :
    realValue (r176TwistedPair o (r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one))
        (r175Embed o (p3fFrame4 o b c ρ) x) (r175Embed o (p3fFrame4 o b c ρ) y)) =
      signed (frameEquiv x) (frameEquiv y) := by
  rw [p3ea_increment_signed_pair]
  simp only [signed,frameEquiv,Equiv.coe_fn_mk,real_add,real_mul,real_neg]
  ring

def splitMul (x y : ℝ × ℝ) : ℝ × ℝ :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)

def lightCoords : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun x := (x.1+x.2,x.1-x.2)
  invFun x := ((x.1+x.2)/2,(x.1-x.2)/2)
  left_inv x := by apply Prod.ext <;> dsimp only <;> ring
  right_inv _x := by apply Prod.ext <;> dsimp only <;> ring

theorem light_mul (x y : ℝ × ℝ) :
    lightCoords (splitMul x y) =
      ((lightCoords x).1*(lightCoords y).1,(lightCoords x).2*(lightCoords y).2) := by
  apply Prod.ext <;> dsimp only [lightCoords,Equiv.coe_fn_mk,splitMul] <;> ring

theorem light_norm (x : ℝ × ℝ) :
    (lightCoords x).1*(lightCoords x).2 = x.1*x.1-x.2*x.2 := by
  dsimp only [lightCoords,Equiv.coe_fn_mk]
  ring

end
end CNNAComparison
#print axioms CNNAComparison.frameEquiv
#print axioms CNNAComparison.frame_pair
#print axioms CNNAComparison.frame_signed
#print axioms CNNAComparison.light_mul
#print axioms CNNAComparison.light_norm
