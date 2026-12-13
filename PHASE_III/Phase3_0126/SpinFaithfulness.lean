import Phase3_0126.SpinChartTransport

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

private theorem p3ed_neg_one_ne_one : -(𝟙 : R175Scalar) ≠ 𝟙 := by
  intro h
  have hp : (𝟘 : R175Scalar) < 𝟙 := TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar))
  have hn := TreeR.ofQ_lt_ofQ (TOField.neg_lt_neg (zero_lt_one (K := QStar)))
  rw [neg_zero,TreeR.ofQ_zero,TreeR.ofQ_neg,TreeR.ofQ_one,h] at hn
  exact TreeR.lt_irrefl _ (TreeR.lt_trans hp hn)

private theorem p3ed_sign_one_detects (a b : Bool) (h : p3edSign a 𝟙 = p3edSign b 𝟙) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (p3ed_neg_one_ne_one h.symm)
  · exact False.elim (p3ed_neg_one_ne_one h)
  · rfl

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b)) (ρ : R248Word b)
local notation "F" => p3fFrame4 o b c ρ
local notation "V" => p3ebVisibleAct o b (c::ρ)

theorem p3ed_visible_one_probe (u v : ResponseSpinFixture.Visible)
    (h : V u (r175Embed o F ⟨𝟘,𝟙,𝟘,𝟙⟩) = V v (r175Embed o F ⟨𝟘,𝟙,𝟘,𝟙⟩)) : u = v := by
  rw [p3ed_response_diagonal,p3ed_response_diagonal] at h
  have h' := r175Embed_injective o F _ _ h
  exact Prod.ext (p3ed_sign_one_detects _ _ (congrArg Cliff.V4.y4 h'))
    (p3ed_sign_one_detects _ _ (congrArg Cliff.V4.y2 h'))

theorem p3ed_actual_action_kernel (q r : ResponseSpinFixture.LiftedUnit) :
    (∀ x, V (ResponseSpinFixture.visible q) x = V (ResponseSpinFixture.visible r) x) ↔
      ResponseSpinFixture.visible q = ResponseSpinFixture.visible r := by
  constructor
  · intro h
    exact p3ed_visible_one_probe o b c ρ _ _ (h _)
  · intro h x
    rw [h]

theorem p3ed_left_distinguishes_center :
    p3ea_leftH o F (p3ebHamiltonLift ResponseSpinFixture.minusOne) (p3ea_writeH o F p3ea_oneH) ≠
      p3ea_leftH o F (p3ebHamiltonLift ResponseSpinFixture.one) (p3ea_writeH o F p3ea_oneH) := by
  intro h
  have h' := congrArg (p3ea_readH o F) h
  unfold p3ea_leftH at h'
  rw [p3ea_read_writeH,p3ea_read_writeH,p3ea_read_writeH] at h'
  unfold p3ea_oneH at h'
  rw [Quat.hmulS_one_right,Quat.hmulS_one_right] at h'
  exact p3ed_neg_one_ne_one (congrArg Quat.H4.a h')

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ed_visible_one_probe
#print axioms LocalStar.Rootless.p3ed_actual_action_kernel
#print axioms LocalStar.Rootless.p3ed_left_distinguishes_center
