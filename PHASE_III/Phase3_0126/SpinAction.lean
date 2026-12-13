import Phase3_0125.ResponseSpin
import Phase3_0125.QuaternionFixture

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

private def p3ebToggle {T : Type} (f : T → T) (b : Bool) (x : T) : T :=
  if b then f x else x

private theorem p3eb_toggle_mul {T : Type} (f : T → T) (hf : ∀ x, f (f x) = x)
    (a b : Bool) (x : T) :
    p3ebToggle f a (p3ebToggle f b x) = p3ebToggle f (Bool.xor a b) x := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exact hf x

private theorem p3eb_toggle_commute {T : Type} (f g : T → T) (h : ∀ x, f (g x) = g (f x))
    (a b : Bool) (x : T) :
    p3ebToggle f a (p3ebToggle g b x) = p3ebToggle g b (p3ebToggle f a x) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exact h x

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "R" => fun j => omegaHaarCompletion_reflection o (r249Deep o b (b+j) π)
local notation "n1" => TreeN.succ TreeN.zero
local notation "n2" => TreeN.succ (TreeN.succ TreeN.zero)
local notation "n3" => TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))
local notation "A" => R n2
local notation "C" => fun v => R n1 (R n3 v)

private theorem p3eb_A_involution (v : H) : A (A v) = v :=
  omegaHaarCompletion_reflection_involution o (r249Deep o b (b+n2) π) v

private theorem p3eb_C_involution (v : H) : C (C v) = v := by
  calc
    C (C v) = R n1 (R n1 (R n3 (R n3 v))) :=
      congrArg (R n1) (p3spin_reflect_commute o b π n1 n3 (by decide) (R n3 v)).symm
    _ = R n3 (R n3 v) :=
      omegaHaarCompletion_reflection_involution o (r249Deep o b (b+n1) π) _
    _ = v := omegaHaarCompletion_reflection_involution o (r249Deep o b (b+n3) π) v

private theorem p3eb_CA_commute (v : H) : C (A v) = A (C v) := by
  change R n1 (R n3 (R n2 v)) = R n2 (R n1 (R n3 v))
  rw [← p3spin_reflect_commute o b π n2 n3 (by decide) v,
    p3spin_reflect_commute o b π n1 n2 (by decide) (R n3 v)]

def p3ebVisibleAct (q : ResponseSpinFixture.Visible) (x : H) : H :=
  p3ebToggle A q.1 (p3ebToggle C q.2 x)

theorem p3eb_visible_act_mul (q r : ResponseSpinFixture.Visible) (x : H) :
    p3ebVisibleAct o b π q (p3ebVisibleAct o b π r x) =
      p3ebVisibleAct o b π (ResponseSpinFixture.vMul q r) x := by
  unfold p3ebVisibleAct ResponseSpinFixture.vMul
  rw [p3eb_toggle_commute C A (p3eb_CA_commute o b π) q.2 r.1,
    p3eb_toggle_mul A (p3eb_A_involution o b π),p3eb_toggle_mul C (p3eb_C_involution o b π)]

theorem p3eb_visible_A (x : H) : p3ebVisibleAct o b π ResponseSpinFixture.A x = A x := rfl

theorem p3eb_visible_B (x : H) : p3ebVisibleAct o b π ResponseSpinFixture.B x = C x := rfl

theorem p3eb_visible_unit (x : H) :
    p3ebVisibleAct o b π (ResponseSpinFixture.visible ResponseSpinFixture.one) x = x := rfl

theorem p3eb_central_sign_invisible (x : H) :
    p3ebVisibleAct o b π (ResponseSpinFixture.visible ResponseSpinFixture.minusOne) x = x := rfl

theorem p3eb_lift_act_mul (q r : ResponseSpinFixture.LiftedUnit) (x : H) :
    p3ebVisibleAct o b π (ResponseSpinFixture.visible q)
      (p3ebVisibleAct o b π (ResponseSpinFixture.visible r) x) =
    p3ebVisibleAct o b π (ResponseSpinFixture.visible (ResponseSpinFixture.mul q r)) x := by
  rw [p3eb_visible_act_mul,ResponseSpinFixture.mul_visible]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ebVisibleAct
#print axioms LocalStar.Rootless.p3eb_visible_act_mul
#print axioms LocalStar.Rootless.p3eb_visible_A
#print axioms LocalStar.Rootless.p3eb_visible_B
#print axioms LocalStar.Rootless.p3eb_visible_unit
#print axioms LocalStar.Rootless.p3eb_central_sign_invisible
#print axioms LocalStar.Rootless.p3eb_lift_act_mul
