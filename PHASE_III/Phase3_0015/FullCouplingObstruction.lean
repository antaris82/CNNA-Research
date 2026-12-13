import Phase3_0012.FrameResponse
import Phase3_0006.ChainHilbert
import Rootless_Global.G646HaarBivectorLieGeneration
import Phase3_0014.DirectedCoupling
import Phase3_0014.PairExchange
import Rootless_Global.G644HaarBivectorCoordinateBridge
import LocalStar.CliffordBivectorLie
import TreeAnalysis.RealOrderApartness

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "F" => p3fFrame4 o b x ρ
local notation "eval" => r181ResponseEval o
local notation "J₄" => eval (p3lBivExpr o b x ρ p3lQuatJ)
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ TreeN.zero)
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))
local notation "n3" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))

def p3oWeightedBiv (a c d f g h : TreeR QStar) : r175Biv := ⟨-a,-c,-f,-d,-g,-h⟩

theorem p3o_weighted_frame_apply (a c d f g h : TreeR QStar) (v : R175Coordinates) :
    eval (p3lBivExpr o b x ρ (p3oWeightedBiv a c d f g h)) (r175Embed o F v) =
      r175Embed o F ⟨-(a*v.y2)+ -(c*v.y3)+ -(d*v.y4),
        a*v.y1+ -(f*v.y3)+ -(g*v.y4),c*v.y1+f*v.y2+ -(h*v.y4),d*v.y1+g*v.y2+h*v.y3⟩ := by
  rw [p3l_eval_biv]
  unfold r175BivAction
  rw [r175Coords_embed]
  apply congrArg (r175Embed o F)
  simp only [p3oWeightedBiv,Cliff.actG,mul_one,neg_mul,neg_neg]

theorem p3o_weighted_J_obstruction (a c d f g h : TreeR QStar) (hd : 𝟘 < d) (hf : 𝟘 < f) :
    let A := eval (p3lBivExpr o b x ρ (p3oWeightedBiv a c d f g h))
    let U := r175Embed o F ⟨𝟙,𝟘,𝟘,𝟘⟩
    A (J₄ U) ≠ J₄ (A U) := by
  dsimp only
  intro he
  rw [p3l_frame_J_apply,p3o_weighted_frame_apply,p3o_weighted_frame_apply,p3l_frame_J_apply] at he
  have hh := congrArg (fun v : R175Coordinates => v.y3) (r175Embed_injective o F _ _ he)
  simp only [neg_zero,mul_zero,mul_one,zero_add,add_zero] at hh
  have hn : -d < 𝟘 := by
    have ht := TreeR.add_lt_add_right (-d) hd
    rw [zero_add,add_neg_cancel] at ht
    exact ht
  rw [← hh] at hn
  exact TreeR.not_lt_of_le (TreeR.le_of_lt hf) hn

def p3oRawWeight (b₀ : TreeN) (π : R248Word b₀) (i j : TreeN) : TreeR QStar :=
  TreeR.ofQ (p3fIncrementQ b₀ π i * p3fIncrementQ b₀ π j)

theorem p3o_raw_weight_pos (i j : TreeN) : (𝟘 : TreeR QStar) < p3oRawWeight b (x::ρ) i j := by
  rw [← TreeR.ofQ_zero]
  exact TreeR.ofQ_lt_ofQ (TOField.mul_pos (p3f_incrementQ_pos b x ρ i) (p3f_incrementQ_pos b x ρ j))

theorem p3o_weight_is_response (i j : TreeN) (h : TreeN.PathLT i j) :
    omegaHaarCompletion_pair o (p3bPathIncrement o b (x::ρ) j)
      (eval (p3nDirectedExpr o b x ρ i j) (p3bPathIncrement o b (x::ρ) i)) = p3oRawWeight b (x::ρ) i j :=
  p3n_directed_forward_energy o b x ρ i j h


def p3oFullWeightedExpr : R181ResponseExpr :=
  p3lBivExpr o b x ρ (p3oWeightedBiv (p3oRawWeight b (x::ρ) n0 n1) (p3oRawWeight b (x::ρ) n0 n2)
    (p3oRawWeight b (x::ρ) n0 n3) (p3oRawWeight b (x::ρ) n1 n2) (p3oRawWeight b (x::ρ) n1 n3)
    (p3oRawWeight b (x::ρ) n2 n3))

theorem p3o_actual_weighted_J_obstruction :
    let A := eval (p3oFullWeightedExpr o b x ρ)
    let U := r175Embed o F ⟨𝟙,𝟘,𝟘,𝟘⟩
    A (J₄ U) ≠ J₄ (A U) :=
  p3o_weighted_J_obstruction o b x ρ _ _ _ _ _ _ (p3o_raw_weight_pos b x ρ n0 n3) (p3o_raw_weight_pos b x ρ n1 n2)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3oWeightedBiv
#print axioms LocalStar.Rootless.p3o_weighted_frame_apply
#print axioms LocalStar.Rootless.p3o_weighted_J_obstruction
#print axioms LocalStar.Rootless.p3oRawWeight
#print axioms LocalStar.Rootless.p3o_raw_weight_pos
#print axioms LocalStar.Rootless.p3o_weight_is_response
#print axioms LocalStar.Rootless.p3oFullWeightedExpr
#print axioms LocalStar.Rootless.p3o_actual_weighted_J_obstruction
