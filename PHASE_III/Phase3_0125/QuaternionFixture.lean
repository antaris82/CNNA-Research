import Init

namespace ResponseSpinFixture

abbrev Visible := Bool × Bool
abbrev LiftedUnit := Bool × Bool × Bool

def vMul (x y : Visible) : Visible :=
  (Bool.xor x.1 y.1, Bool.xor x.2 y.2)

def visible (q : LiftedUnit) : Visible := (q.1,q.2.1)

def mul (q r : LiftedUnit) : LiftedUnit :=
  (Bool.xor q.1 r.1, Bool.xor q.2.1 r.2.1,
    Bool.xor (Bool.xor q.2.2 r.2.2)
      (Bool.xor (q.2.1 && r.1) (Bool.xor (q.1 && r.1) (q.2.1 && r.2.1))))

def A : Visible := (true,false)
def B : Visible := (false,true)
def one : LiftedUnit := (false,false,false)
def minusOne : LiftedUnit := (false,false,true)

theorem aLift_sq (q : LiftedUnit) (h : visible q = A) : mul q q = minusOne := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;> first | contradiction | rfl

theorem all_lift_commutators (q r : LiftedUnit) (hq : visible q = A) (hr : visible r = B) :
    mul q (mul r (mul (mul minusOne q) (mul minusOne r))) = minusOne := by
  obtain ⟨a,b,c⟩ := q
  obtain ⟨d,e,f⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> first | contradiction | rfl

theorem mul_visible (q r : LiftedUnit) : visible (mul q r) = vMul (visible q) (visible r) := rfl

private theorem p3ee_idem_eq_one (q : LiftedUnit) (h : mul q q = q) : q = one := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;> first | rfl | (exact absurd h (by decide))

theorem no_unit_preserving_lift (s : Visible → LiftedUnit)
    (hs : ∀ x, visible (s x) = x)
    (hm : ∀ x y, s (vMul x y) = mul (s x) (s y)) : False := by
  have h1 : s (visible one) = one :=
    p3ee_idem_eq_one _ (by have h := hm (visible one) (visible one); exact h.symm)
  have h := hm A A
  change s (visible one) = mul (s A) (s A) at h
  rw [h1,aLift_sq _ (hs A)] at h
  contradiction

end ResponseSpinFixture

#print axioms ResponseSpinFixture.aLift_sq
#print axioms ResponseSpinFixture.all_lift_commutators
#print axioms ResponseSpinFixture.mul_visible
#print axioms ResponseSpinFixture.no_unit_preserving_lift
