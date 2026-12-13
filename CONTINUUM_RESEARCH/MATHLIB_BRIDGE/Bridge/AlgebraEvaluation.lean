import Bridge.RealEvaluation
import Rootless_Global.G637HaarRotationCoordinates
import LocalStar.TransverseQuaternion
import Mathlib.Algebra.Quaternion
import Dynamics.NullSectorTask20.Identification
import Dynamics.NullSectorTask01.SplitComplex
import Mathlib.Basic.Complex.Basic

namespace CNNAComparison
open LocalStar LocalStar.Rootless CSR CRing
noncomputable section

def complexValue (z : r173RotationCoord) : ℂ := ⟨realValue z.1, realValue z.2⟩

def complexInput (z : ℂ) : r173RotationCoord := (realInput z.re,realInput z.im)

theorem complexValue_input (z : ℂ) : complexValue (complexInput z) = z := by
  apply Complex.ext <;> exact realInput_spec _

theorem complexValue_mul (z w : r173RotationCoord) :
    complexValue (r173RotationMul z w) = complexValue z * complexValue w := by
  apply Complex.ext
  · simp only [complexValue,r173RotationMul,real_add,real_neg,real_mul,Complex.mul_re]; ring
  · simp only [complexValue,r173RotationMul,real_add,real_mul,Complex.mul_im]; ring

def quaternionValue (q : Quat.H4 TreeRStar) : Quaternion ℝ :=
  ⟨realValue q.a,realValue q.x1,realValue q.x2,realValue q.x3⟩

def quaternionInput (q : Quaternion ℝ) : Quat.H4 TreeRStar :=
  ⟨realInput q.re,realInput q.imI,realInput q.imJ,realInput q.imK⟩

theorem quaternionValue_mul (q r : Quat.H4 TreeRStar) :
    quaternionValue (Quat.hmulS 𝟙 q r) = quaternionValue q * quaternionValue r := by
  ext <;> simp only [quaternionValue,Quat.hmulS,Zorn.dot3,Zorn.crs,real_add,real_mul,real_neg,real_one,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

theorem quaternionValue_norm (q : Quat.H4 TreeRStar) :
    realValue (Quat.normH q) = Quaternion.normSq (quaternionValue q) := by
  rw [Quaternion.normSq_def']
  unfold Quat.normH Zorn.dot3 quaternionValue
  simp only [real_add,real_mul]
  ring

theorem quaternionValue_conj (q : Quat.H4 TreeRStar) :
    quaternionValue (Quat.conjH q) = star (quaternionValue q) := by
  ext <;> simp only [quaternionValue,Quat.conjH,real_neg,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]

theorem quaternionValue_input (q : Quaternion ℝ) : quaternionValue (quaternionInput q) = q := by
  ext <;> exact realInput_spec _

theorem quaternionValue_injective : Function.Injective quaternionValue := by
  intro q r h
  exact Quat.h4_ext (real_injective (congrArg (fun z : Quaternion ℝ => z.re) h))
    (real_injective (congrArg (fun z : Quaternion ℝ => z.imI) h))
    (real_injective (congrArg (fun z : Quaternion ℝ => z.imJ) h))
    (real_injective (congrArg (fun z : Quaternion ℝ => z.imK) h))

theorem quaternionValue_one :
    quaternionValue (⟨𝟙,𝟘,𝟘,𝟘⟩ : Quat.H4 TreeRStar) = 1 := by
  ext <;> simp only [quaternionValue,real_one,real_zero,Quaternion.re_one,
    Quaternion.imI_one,Quaternion.imJ_one,Quaternion.imK_one]

theorem complexValue_one : complexValue r173RotationOne = 1 := by
  apply Complex.ext <;> simp only [complexValue,r173RotationOne,real_one,real_zero,Complex.one_re,Complex.one_im]


theorem dynamics_quaternion_mul (q r : Quat.H4 TreeRStar) :
    NullSectorTask20.fromQuat (quaternionValue (Quat.hmulS 𝟙 q r)) =
      NullSectorTask08.wit8Mul (NullSectorTask20.fromQuat (quaternionValue q))
        (NullSectorTask20.fromQuat (quaternionValue r)) := by
  rw [quaternionValue_mul,NullSectorTask20.fromQuat_mul]

end
end CNNAComparison
#print axioms CNNAComparison.complexValue_mul
#print axioms CNNAComparison.quaternionValue_mul
#print axioms CNNAComparison.quaternionValue_norm
#print axioms CNNAComparison.quaternionValue_conj
#print axioms CNNAComparison.quaternionValue_input
#print axioms CNNAComparison.quaternionValue_injective

#print axioms CNNAComparison.quaternionValue_one
#print axioms CNNAComparison.complexValue_one
