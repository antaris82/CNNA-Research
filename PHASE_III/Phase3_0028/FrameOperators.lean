import Phase3_0027.FrameBridge
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "R" => p3hPairRealize o b x ρ
local notation "F" => p3fFrame4 o b x ρ
local notation "T" => p3zConjugatedJ o b x ρ (TreeN.succ TreeN.zero) (TreeN.succ (TreeN.succ TreeN.zero))
local notation "L" => p3aaFrameLift o b x ρ
local notation "eval" => r181ResponseEval o


theorem p3ab_response_point_J (v : R175Coordinates) :
    R (T 𝟙 𝟘 (L v)) = eval (p3lBivExpr o b x ρ p3lQuatJ) (r175Embed o F v) := by
  rw [p3aa_conjugated_frame_lift,p3aa_frame_lift_realize,p3l_frame_J_apply]
  apply congrArg (r175Embed o F)
  apply Cliff.v4_ext
  · change -(𝟙*v.y2+𝟘*v.y3) = -v.y2
    rw [one_mul,zero_mul,add_zero]
  · change 𝟙*v.y1+𝟘*v.y4 = v.y1
    rw [one_mul,zero_mul,add_zero]
  · change -(𝟙*v.y4)+𝟘*v.y1 = -v.y4
    rw [one_mul,zero_mul,add_zero]
  · change 𝟙*v.y3+ -(𝟘*v.y2) = v.y3
    rw [one_mul,zero_mul,neg_zero,add_zero]


theorem p3ab_response_point_I (v : R175Coordinates) :
    R (T 𝟘 𝟙 (L v)) = eval (p3lBivExpr o b x ρ p3lQuatI) (r175Embed o F v) := by
  rw [p3aa_conjugated_frame_lift,p3aa_frame_lift_realize,p3l_frame_I_apply]
  apply congrArg (r175Embed o F)
  apply Cliff.v4_ext
  · change -(𝟘*v.y2+𝟙*v.y3) = -v.y3
    rw [one_mul,zero_mul,zero_add]
  · change 𝟘*v.y1+𝟙*v.y4 = v.y4
    rw [one_mul,zero_mul,zero_add]
  · change -(𝟘*v.y4)+𝟙*v.y1 = v.y1
    rw [one_mul,zero_mul,neg_zero,zero_add]
  · change 𝟘*v.y3+ -(𝟙*v.y2) = -v.y2
    rw [one_mul,zero_mul,zero_add]
end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ab_response_point_J
#print axioms LocalStar.Rootless.p3ab_response_point_I
