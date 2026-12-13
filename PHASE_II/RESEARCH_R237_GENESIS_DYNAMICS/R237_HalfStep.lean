import ConsolidatedR84.SqrtTotal
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_SpectralProjectors
import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore
import RESEARCH_R237_GENESIS_DYNAMICS.R237_SplitMotion

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r237_cert_unit_half : polyCheck ((PE.var TreeN.zero)+(PE.one+(-(PE.var TreeN.zero)))) PE.one = true := by decide +kernel
private theorem r237_alg_unit_half (l : TreeR QStar) : (l+(𝟙+(-l))) = 𝟙 :=
  polyCheck_sound (ρ := lookup [l]) r237_cert_unit_half

private theorem r237_cert_squareprod : polyCheck (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) (((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*((PE.var TreeN.zero)*(PE.var TreeN.zero))) = true := by decide +kernel
private theorem r237_alg_squareprod (a b : TreeR QStar) : ((a*b)*(a*b)) = ((b*b)*(a*a)) :=
  polyCheck_sound (ρ := lookup [a,b]) r237_cert_squareprod

private theorem r237_cert_half_real : polyCheck ((PE.var TreeN.zero)+(-(PE.one+(-(PE.var TreeN.zero))))) (((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one)) = true := by decide +kernel
private theorem r237_alg_half_real (l : TreeR QStar) : (l+(-(𝟙+(-l)))) = (((𝟙+𝟙)*l)+(-𝟙)) :=
  polyCheck_sound (ρ := lookup [l]) r237_cert_half_real

private theorem r237_cert_half_imag : polyCheck (((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))+((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) ((PE.one+PE.one)*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r237_alg_half_imag (a b : TreeR QStar) : ((b*a)+(a*b)) = ((𝟙+𝟙)*(a*b)) :=
  polyCheck_sound (ρ := lookup [a,b]) r237_cert_half_imag

theorem r237_lambda_nonneg : (𝟘 : TreeR QStar) ≤ r229L :=
  TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)))

theorem r237_complement_nonneg : (𝟘 : TreeR QStar) ≤ 𝟙 + -r229L := by
  change (𝟘 : TreeR QStar) ≤ 𝟙 + -(TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one))))
  rw [← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  apply TreeR.ofQ_le_ofQ
  apply TOField.sub_nonneg_of_le
  have h := eps_le_eps (K := QStar) (TreeN.zero_le (TreeN.succ (TreeN.succ TreeN.one)))
  rw [eps_zero] at h
  exact h

def r237HalfCoord : r173RotationCoord :=
  (r84C_sqrtR r229L,r84C_sqrtR (𝟙 + -r229L))

theorem r237_half_coord_unit : r173RotationUnit r237HalfCoord := by
  change r84C_sqrtR r229L*r84C_sqrtR r229L + r84C_sqrtR (𝟙 + -r229L)*r84C_sqrtR (𝟙 + -r229L) = 𝟙
  rw [r84C_sqrtR_square _ r237_lambda_nonneg,r84C_sqrtR_square _ r237_complement_nonneg]
  exact r237_alg_unit_half _

theorem r237_D_nonneg : (𝟘 : TreeR QStar) ≤ r234D := by
  rw [r234_inverse_explicit]
  exact TreeR.le_of_lt (TreeR.mul_pos (TreeR.ofQ_lt_ofQ (inv_pos r162EightQ_pos)) r162SqrtSevenReal_pos)

theorem r237_half_product : r237HalfCoord.1*r237HalfCoord.2 = r234D := by
  change r84C_sqrtR r229L*r84C_sqrtR (𝟙 + -r229L) = r234D
  apply r83C_nonneg_square_root_unique _ _
    (r84C_mul_nonneg (r84C_sqrtR_nonneg _) (r84C_sqrtR_nonneg _)) r237_D_nonneg
  change (r84C_sqrtR r229L*r84C_sqrtR (𝟙 + -r229L))*(r84C_sqrtR r229L*r84C_sqrtR (𝟙 + -r229L)) = r234D*r234D
  rw [r237_alg_squareprod,r84C_sqrtR_square _ r237_lambda_nonneg,r84C_sqrtR_square _ r237_complement_nonneg,r234_inverse_square]

theorem r237_half_coord_square : r173RotationMul r237HalfCoord r237HalfCoord = (r234Cos,r234Sin) := by
  apply Prod.ext
  · change r84C_sqrtR r229L*r84C_sqrtR r229L + -(r84C_sqrtR (𝟙 + -r229L)*r84C_sqrtR (𝟙 + -r229L)) = r234Cos
    rw [r84C_sqrtR_square _ r237_lambda_nonneg,r84C_sqrtR_square _ r237_complement_nonneg]
    exact r237_alg_half_real _
  · change r237HalfCoord.2*r237HalfCoord.1+r237HalfCoord.1*r237HalfCoord.2 = r234Sin
    rw [r237_alg_half_imag,r237_half_product] <;> rfl

def r237HalfAction (o : OmegaNode TreeN.zero) (x y : TreeR QStar) : R174Vector o :=
  r230Plane o (r237HalfCoord.1*x + -(r237HalfCoord.2*y)) (r237HalfCoord.2*x+r237HalfCoord.1*y)

theorem r237_half_action_pair (o : OmegaNode TreeN.zero) (x y u v : TreeR QStar) :
    omegaHaarCompletion_pair o (r237HalfAction o x y) (r237HalfAction o u v) =
      omegaHaarCompletion_pair o (r230Plane o x y) (r230Plane o u v) := by
  unfold r237HalfAction
  rw [r237_plane_pair,r237_plane_pair,r173Rotation_dot_identity]
  have h : r237HalfCoord.1*r237HalfCoord.1+r237HalfCoord.2*r237HalfCoord.2 = 𝟙 := r237_half_coord_unit
  rw [h,one_mul]

theorem r237_half_action_twice (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r237HalfAction o (r237HalfCoord.1*x + -(r237HalfCoord.2*y)) (r237HalfCoord.2*x+r237HalfCoord.1*y) =
      r234T o (r230Plane o x y) := by
  unfold r237HalfAction
  rw [r234_T_plane]
  have h1 := congrArg Prod.fst r237_half_coord_square
  have h2 := congrArg Prod.snd r237_half_coord_square
  change r237HalfCoord.1*r237HalfCoord.1 + -(r237HalfCoord.2*r237HalfCoord.2) = r234Cos at h1
  change r237HalfCoord.2*r237HalfCoord.1+r237HalfCoord.1*r237HalfCoord.2 = r234Sin at h2
  rw [← r173Rotation_assocReal_identity r237HalfCoord.1 r237HalfCoord.2 r237HalfCoord.1 r237HalfCoord.2 x y]
  rw [← r173Rotation_assocImag_identity r237HalfCoord.1 r237HalfCoord.2 r237HalfCoord.1 r237HalfCoord.2 x y,h1,h2]

end LocalStar.Rootless
