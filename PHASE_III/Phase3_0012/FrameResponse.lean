import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G553HaarCompletionRealScaling
import Phase3_0011.GlobalMatrixUnits
import Rootless_Global.G615HaarPolarFrameTransport
import LocalStar.CliffordBivectorLie
import Phase3_0006.ComplexLie
import Phase3_0006.ChainHilbert
import Rootless_Global.G644HaarBivectorCoordinateBridge
import Rootless_Global.G646HaarBivectorLieGeneration
import Rootless_Global.G647HaarQuaternionLieBridge
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G702HaarResponseRankOne
import Rootless_Global.G685HaarGeneratedResponseAlgebra

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "F" => p3fFrame4 o b x ρ
local notation "S" => omegaHaarCompletion_scale o
local notation "E" => omegaHaarCompletion_pair o
local notation "eval" => r181ResponseEval o
local notation "M" => p3kGlobalMatrixExpr o b x ρ
local notation "addH" => omegaHaarCompletion_add o
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ TreeN.zero)
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))
local notation "n3" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))

def p3lTripleExpr (j i k l : TreeN) (a d f : TreeR QStar) : R181ResponseExpr :=
  .sum (.sum (.scale a (M j i)) (.scale d (M j k))) (.scale f (M j l))

theorem p3l_eval_triple (j i k l : TreeN) (a d f : TreeR QStar) (X : H) :
    eval (p3lTripleExpr o b x ρ j i k l a d f) X = S (a*E (e i) X+d*E (e k) X+f*E (e l) X) (e j) := by
  change addH (addH (S a (eval (M j i) X)) (S d (eval (M j k) X))) (S f (eval (M j l) X)) = _
  rw [p3k_eval_global_matrix,p3k_eval_global_matrix,p3k_eval_global_matrix]
  unfold r184Outer
  rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    omegaHaarCompletion_scale_add_scalar,omegaHaarCompletion_scale_add_scalar]

def p3lBivExpr (B : r175Biv) : R181ResponseExpr :=
  .sum (.sum (p3lTripleExpr o b x ρ n0 n1 n2 n3 B.b12 B.b13 B.b14)
    (p3lTripleExpr o b x ρ n1 n0 n2 n3 (-B.b12) B.b23 B.b24))
    (.sum (p3lTripleExpr o b x ρ n2 n0 n1 n3 (-B.b13) (-B.b23) B.b34)
    (p3lTripleExpr o b x ρ n3 n0 n1 n2 (-B.b14) (-B.b24) (-B.b34)))

theorem p3l_eval_biv (B : r175Biv) (X : H) : eval (p3lBivExpr o b x ρ B) X = r175BivAction o F B X := by
  change addH (addH (eval (p3lTripleExpr o b x ρ n0 n1 n2 n3 B.b12 B.b13 B.b14) X)
    (eval (p3lTripleExpr o b x ρ n1 n0 n2 n3 (-B.b12) B.b23 B.b24) X))
    (addH (eval (p3lTripleExpr o b x ρ n2 n0 n1 n3 (-B.b13) (-B.b23) B.b34) X)
    (eval (p3lTripleExpr o b x ρ n3 n0 n1 n2 (-B.b14) (-B.b24) (-B.b34)) X)) = _
  rw [p3l_eval_triple,p3l_eval_triple,p3l_eval_triple,p3l_eval_triple]
  unfold r175BivAction r175Embed r169Frame r175Coords
  change _ = addH (addH (S (Cliff.actG 𝟙 𝟙 𝟙 𝟙 B ⟨E X (e n0),E X (e n1),E X (e n2),E X (e n3)⟩).y1 (e n0))
    (S (Cliff.actG 𝟙 𝟙 𝟙 𝟙 B ⟨E X (e n0),E X (e n1),E X (e n2),E X (e n3)⟩).y2 (e n1)))
    (addH (S (Cliff.actG 𝟙 𝟙 𝟙 𝟙 B ⟨E X (e n0),E X (e n1),E X (e n2),E X (e n3)⟩).y3 (e n2))
    (S (Cliff.actG 𝟙 𝟙 𝟙 𝟙 B ⟨E X (e n0),E X (e n1),E X (e n2),E X (e n3)⟩).y4 (e n3)))
  simp only [Cliff.actG,mul_one,neg_mul,omegaHaarCompletion_pair_comm o X]

def p3lQuatJ : r175Biv := Cliff.negB (Cliff.addB r175E12 r175E34)
def p3lQuatI : r175Biv := Cliff.addB (Cliff.negB r175E13) r175E24

theorem p3l_frame_J_apply (v : R175Coordinates) :
    eval (p3lBivExpr o b x ρ p3lQuatJ) (r175Embed o F v) = r175Embed o F ⟨-v.y2,v.y1,-v.y4,v.y3⟩ := by
  rw [p3l_eval_biv]
  unfold r175BivAction
  rw [r175Coords_embed]
  apply congrArg (r175Embed o F)
  cases v
  simp only [p3lQuatJ,Cliff.actG,Cliff.negB,Cliff.addB,r175E12,r175E34,zero_add,add_zero,neg_zero,mul_one,one_mul,zero_mul,neg_mul,neg_neg]

theorem p3l_frame_I_apply (v : R175Coordinates) :
    eval (p3lBivExpr o b x ρ p3lQuatI) (r175Embed o F v) = r175Embed o F ⟨-v.y3,v.y4,v.y1,-v.y2⟩ := by
  rw [p3l_eval_biv]
  unfold r175BivAction
  rw [r175Coords_embed]
  apply congrArg (r175Embed o F)
  cases v
  simp only [p3lQuatI,Cliff.actG,Cliff.negB,Cliff.addB,r175E13,r175E24,zero_add,add_zero,neg_zero,mul_one,one_mul,zero_mul,neg_mul,neg_neg]

theorem p3l_frame_J_square (v : R175Coordinates) :
    eval (p3lBivExpr o b x ρ p3lQuatJ) (eval (p3lBivExpr o b x ρ p3lQuatJ) (r175Embed o F v)) = r175Embed o F (Cliff.negV4 v) := by
  rw [p3l_frame_J_apply,p3l_frame_J_apply] <;> rfl

theorem p3l_frame_I_square (v : R175Coordinates) :
    eval (p3lBivExpr o b x ρ p3lQuatI) (eval (p3lBivExpr o b x ρ p3lQuatI) (r175Embed o F v)) = r175Embed o F (Cliff.negV4 v) := by
  rw [p3l_frame_I_apply,p3l_frame_I_apply] <;> rfl

theorem p3l_frame_IJ_coordinates (v : R175Coordinates) :
    eval (p3lBivExpr o b x ρ p3lQuatI) (eval (p3lBivExpr o b x ρ p3lQuatJ) (r175Embed o F v)) = r175Embed o F ⟨v.y4,v.y3,-v.y2,-v.y1⟩ := by
  rw [p3l_frame_J_apply,p3l_frame_I_apply] <;> simp only [neg_neg]

theorem p3l_frame_JI_coordinates (v : R175Coordinates) :
    eval (p3lBivExpr o b x ρ p3lQuatJ) (eval (p3lBivExpr o b x ρ p3lQuatI) (r175Embed o F v)) = r175Embed o F ⟨-v.y4,-v.y3,v.y2,v.y1⟩ := by
  rw [p3l_frame_I_apply,p3l_frame_J_apply] <;> simp only [neg_neg]

theorem p3l_frame_IJ_square (v : R175Coordinates) :
    eval (p3lBivExpr o b x ρ p3lQuatI) (eval (p3lBivExpr o b x ρ p3lQuatJ)
      (eval (p3lBivExpr o b x ρ p3lQuatI) (eval (p3lBivExpr o b x ρ p3lQuatJ) (r175Embed o F v)))) =
      r175Embed o F (Cliff.negV4 v) := by
  rw [p3l_frame_IJ_coordinates,p3l_frame_IJ_coordinates] <;> rfl

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3lTripleExpr
#print axioms LocalStar.Rootless.p3l_eval_triple
#print axioms LocalStar.Rootless.p3lBivExpr
#print axioms LocalStar.Rootless.p3l_eval_biv
#print axioms LocalStar.Rootless.p3lQuatJ
#print axioms LocalStar.Rootless.p3lQuatI
#print axioms LocalStar.Rootless.p3l_frame_J_apply
#print axioms LocalStar.Rootless.p3l_frame_I_apply
#print axioms LocalStar.Rootless.p3l_frame_J_square
#print axioms LocalStar.Rootless.p3l_frame_I_square
#print axioms LocalStar.Rootless.p3l_frame_IJ_coordinates
#print axioms LocalStar.Rootless.p3l_frame_JI_coordinates
#print axioms LocalStar.Rootless.p3l_frame_IJ_square
