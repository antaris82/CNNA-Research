import Phase3_0126.SpinHamilton
import Phase3_0126.WanderingIncrement

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

set_option maxHeartbeats 2400000

def p3edSign (b : Bool) (x : R175Scalar) : R175Scalar := if b then -x else x

def p3edDiag (v : ResponseSpinFixture.Visible) (x : R175Coordinates) : R175Coordinates :=
  ⟨x.y1, p3edSign v.2 x.y2, p3edSign (Bool.xor v.1 v.2) x.y3, p3edSign v.1 x.y4⟩

theorem p3ed_conj_visible (q : ResponseSpinFixture.LiftedUnit) (x : R175Coordinates) :
    p3ebHamiltonConj q x = p3edDiag (ResponseSpinFixture.visible q) x := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;>
    cases x <;> simp only [p3ebHamiltonConj,p3ebHamiltonLift,p3edDiag,ResponseSpinFixture.visible,
      p3edSign,Bool.xor,Bool.bne_false,Bool.bne_true,Bool.not,Bool.false_eq_true,ite_false,ite_true,
      r175FromHamilton,r175ToHamilton,Quat.hmulS,Quat.conjH,Zorn.dot3,Zorn.crs,
      zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,neg_zero,neg_mul,mul_neg,neg_neg]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "F" => p3fFrame4 o b c ρ
local notation "V" => p3ebVisibleAct o b (c::ρ)

theorem p3ed_response_diagonal (v : ResponseSpinFixture.Visible) (x : R175Coordinates) :
    V v (r175Embed o F x) = r175Embed o F (p3edDiag v x) := by
  obtain ⟨a,d⟩ := v
  cases a <;> cases d
  · rfl
  · exact (p3eb_response_hamilton_B o b c ρ x).trans
      (congrArg (r175Embed o F) (p3ed_conj_visible (false,true,false) x))
  · exact (p3eb_response_hamilton_A o b c ρ x).trans
      (congrArg (r175Embed o F) (p3ed_conj_visible (true,false,false) x))
  · have hB := p3eb_response_hamilton_B o b c ρ x
    have hA := p3eb_response_hamilton_A o b c ρ (p3ebHamiltonConj (false,true,false) x)
    calc
      _ = V ResponseSpinFixture.A (V ResponseSpinFixture.B (r175Embed o F x)) :=
        (p3eb_visible_act_mul o b (c::ρ) ResponseSpinFixture.A ResponseSpinFixture.B _).symm
      _ = _ := (congrArg (V ResponseSpinFixture.A) hB).trans
        (hA.trans (congrArg (r175Embed o F) (by
          rw [p3eb_hamilton_conj_B,p3eb_hamilton_conj_A]
          simp only [p3edDiag,p3edSign,Bool.xor,Bool.bne_true,Bool.not,Bool.false_eq_true,ite_false,ite_true,neg_neg])))

theorem p3ed_response_all_lifts (q : ResponseSpinFixture.LiftedUnit) (x : R175Coordinates) :
    V (ResponseSpinFixture.visible q) (r175Embed o F x) =
      r175Embed o F (p3ebHamiltonConj q x) := by
  rw [p3ed_conj_visible]
  exact p3ed_response_diagonal o b c ρ _ x

theorem p3ed_response_parity (x : R175Coordinates) :
    omegaHaarCompletion_reflection o (r249Deep o b (b + TreeN.succ TreeN.zero) (c::ρ))
      (r175Embed o F x) =
    r175Embed o F (r175FromHamilton (Quat.conjH (r175ToHamilton x))) := by
  let r := r249Deep o b (b + TreeN.succ TreeN.zero) (c::ρ)
  obtain ⟨h0,h1,h2,h3⟩ := p3spin_marked_signs o b (c::ρ)
  have he := r177Frame_diagonal o F (omegaHaarCompletion_reflection o r)
    (omegaHaarCompletion_reflection_selfAdjoint o r) ⟨𝟙,-𝟙,-𝟙,-𝟙⟩
    (h0.trans (omegaHaarCompletion_scale_one o (F).a).symm)
    (h1.trans (r177Scale_negOne o (F).b).symm)
    (h2.trans (r177Scale_negOne o (F).c).symm)
    (h3.trans (r177Scale_negOne o (F).d).symm) x
  exact he.trans (congrArg (r175Embed o F) (by
    simp only [r177SignVector,r175FromHamilton,r175ToHamilton,Quat.conjH,one_mul,neg_mul]))

end

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "D" => omegaHaarCompletion_difference o
local notation "B" => omegaHaarCompletion_pair o
local notation "M" => omegaHaarCompletion_add o
local notation "W" => p3ebIncrement o

theorem p3ed_increment_telescope (a b c : OmegaHaarAnchorIndex) (x : H) :
    M (W a b x) (W b c x) = W a c x := by
  apply omegaHaarCompletion_pair_ext o
  intro y
  simp only [p3ebIncrement,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
  let X := B y (P a x)
  let Y := B y (P b x)
  let Z := B y (P c x)
  change (Y + -X) + (Z + -Y) = Z + -X
  rw [add_comm Y (-X),add_assoc,add_comm Z (-Y),← add_assoc Y (-Y) Z,add_neg_cancel,zero_add,add_comm]

theorem p3ed_increment_range_transport (t : TreeZ) (a d : OmegaHaarAnchorIndex) (x : H) :
    W a d x = x ↔
      W (r237TranslateAnchor (-t) a) (r237TranslateAnchor (-t) d)
        (p3selTransport t o x) = p3selTransport t o x := by
  rw [← p3eb_increment_transport]
  constructor
  · exact congrArg (p3selTransport t o)
  · intro h
    have hh := congrArg (p3selTransport (-t) o) h
    rw [p3sel_transport_inverse,p3sel_transport_inverse] at hh
    exact hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ed_conj_visible
#print axioms LocalStar.Rootless.p3ed_response_diagonal
#print axioms LocalStar.Rootless.p3ed_response_all_lifts
#print axioms LocalStar.Rootless.p3ed_response_parity
#print axioms LocalStar.Rootless.p3ed_increment_telescope
#print axioms LocalStar.Rootless.p3ed_increment_range_transport
