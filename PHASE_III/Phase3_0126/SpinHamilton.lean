import Phase3_0126.SpinAction
import Phase3_0126.MarkedAlgebras

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

set_option maxHeartbeats 3000000

def p3ebHamiltonLift (q : ResponseSpinFixture.LiftedUnit) : Quat.H4 R175Scalar :=
  match q with
  | (false,false,false) => ⟨𝟙,𝟘,𝟘,𝟘⟩
  | (false,false,true) => ⟨-𝟙,𝟘,𝟘,𝟘⟩
  | (true,false,false) => ⟨𝟘,𝟙,𝟘,𝟘⟩
  | (true,false,true) => ⟨𝟘,-𝟙,𝟘,𝟘⟩
  | (false,true,false) => ⟨𝟘,𝟘,𝟘,𝟙⟩
  | (false,true,true) => ⟨𝟘,𝟘,𝟘,-𝟙⟩
  | (true,true,false) => ⟨𝟘,𝟘,-𝟙,𝟘⟩
  | (true,true,true) => ⟨𝟘,𝟘,𝟙,𝟘⟩

theorem p3eb_hamilton_lift_mul (q r : ResponseSpinFixture.LiftedUnit) :
    p3ebHamiltonLift (ResponseSpinFixture.mul q r) =
      Quat.hmulS 𝟙 (p3ebHamiltonLift q) (p3ebHamiltonLift r) := by
  obtain ⟨a,b,c⟩ := q
  obtain ⟨d,e,f⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    apply Quat.h4_ext <;>
    simp only [ResponseSpinFixture.mul,Bool.xor,Bool.and,Bool.not,Bool.bne_false,Bool.bne_true,p3ebHamiltonLift,Quat.hmulS,Zorn.dot3,Zorn.crs,
      mul_zero,mul_one,zero_add,add_zero,neg_zero,mul_neg,neg_neg]

def p3ebHamiltonConj (q : ResponseSpinFixture.LiftedUnit) (x : R175Coordinates) : R175Coordinates :=
  r175FromHamilton (Quat.hmulS 𝟙 (Quat.hmulS 𝟙 (p3ebHamiltonLift q) (r175ToHamilton x))
    (Quat.conjH (p3ebHamiltonLift q)))

theorem p3eb_hamilton_conj_A (x : R175Coordinates) :
    p3ebHamiltonConj (true,false,false) x = ⟨x.y1,x.y2,-x.y3,-x.y4⟩ := by
  cases x
  simp only [p3ebHamiltonConj,p3ebHamiltonLift,r175FromHamilton,r175ToHamilton,Quat.hmulS,Quat.conjH,
    Zorn.dot3,Zorn.crs,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,neg_zero,mul_neg,neg_neg]

theorem p3eb_hamilton_conj_B (x : R175Coordinates) :
    p3ebHamiltonConj (false,true,false) x = ⟨x.y1,-x.y2,-x.y3,x.y4⟩ := by
  cases x
  simp only [p3ebHamiltonConj,p3ebHamiltonLift,r175FromHamilton,r175ToHamilton,Quat.hmulS,Quat.conjH,
    Zorn.dot3,Zorn.crs,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,neg_zero,mul_neg,neg_neg]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "F" => p3fFrame4 o b c ρ
local notation "a" => fun j => r249Deep o b (b+j) (c::ρ)
local notation "R" => fun j => omegaHaarCompletion_reflection o (r249Deep o b (b+j) (c::ρ))
local notation "n1" => TreeN.succ TreeN.zero
local notation "n2" => TreeN.succ (TreeN.succ TreeN.zero)
local notation "n3" => TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))
local notation "A" => R n2
local notation "C" => fun v => R n1 (R n3 v)

private theorem p3eb_B_selfAdjoint : R165SelfAdjoint o C := by
  intro u v
  change omegaHaarCompletion_pair o (R n1 (R n3 u)) v =
    omegaHaarCompletion_pair o u (R n1 (R n3 v))
  rw [omegaHaarCompletion_reflection_selfAdjoint o (a n1),
    omegaHaarCompletion_reflection_selfAdjoint o (a n3)]
  exact congrArg (omegaHaarCompletion_pair o u)
    (p3spin_reflect_commute o b (c::ρ) n1 n3 (by decide) v).symm

theorem p3eb_response_hamilton_A (x : R175Coordinates) :
    p3ebVisibleAct o b (c::ρ) ResponseSpinFixture.A (r175Embed o F x) =
      r175Embed o F (p3ebHamiltonConj (true,false,false) x) := by
  rw [p3eb_visible_A,p3eb_hamilton_conj_A]
  obtain ⟨h0,h1,h2,h3⟩ := p3spin_A_signs o b (c::ρ)
  have h := r177Frame_diagonal o F A (omegaHaarCompletion_reflection_selfAdjoint o (a n2))
    ⟨𝟙,𝟙,-𝟙,-𝟙⟩
    (h0.trans (omegaHaarCompletion_scale_one o (F).a).symm)
    (h1.trans (omegaHaarCompletion_scale_one o (F).b).symm)
    (h2.trans (r177Scale_negOne o (F).c).symm)
    (h3.trans (r177Scale_negOne o (F).d).symm) x
  exact h.trans (congrArg (r175Embed o F) (by simp only [r177SignVector,one_mul,neg_mul]))

theorem p3eb_response_hamilton_B (x : R175Coordinates) :
    p3ebVisibleAct o b (c::ρ) ResponseSpinFixture.B (r175Embed o F x) =
      r175Embed o F (p3ebHamiltonConj (false,true,false) x) := by
  rw [p3eb_visible_B,p3eb_hamilton_conj_B]
  obtain ⟨h0,h1,h2,h3⟩ := p3spin_B_signs o b (c::ρ)
  have h := r177Frame_diagonal o F C (p3eb_B_selfAdjoint o b c ρ)
    ⟨𝟙,-𝟙,-𝟙,𝟙⟩
    (h0.trans (omegaHaarCompletion_scale_one o (F).a).symm)
    (h1.trans (r177Scale_negOne o (F).b).symm)
    (h2.trans (r177Scale_negOne o (F).c).symm)
    (h3.trans (omegaHaarCompletion_scale_one o (F).d).symm) x
  exact h.trans (congrArg (r175Embed o F) (by simp only [r177SignVector,one_mul,neg_mul]))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ebHamiltonLift
#print axioms LocalStar.Rootless.p3eb_hamilton_lift_mul
#print axioms LocalStar.Rootless.p3ebHamiltonConj
#print axioms LocalStar.Rootless.p3eb_hamilton_conj_A
#print axioms LocalStar.Rootless.p3eb_hamilton_conj_B
#print axioms LocalStar.Rootless.p3eb_response_hamilton_A
#print axioms LocalStar.Rootless.p3eb_response_hamilton_B
