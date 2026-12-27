import Phase3_0261.CL288JointStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.JointStep
namespace CNNA.ExteriorChoice
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "D" => r173RotationNorm
local notation "q" => cl104Beta
local notation "a" => cl104A

def blank : Stream := fun _ => czero
def finish (x y z : C) : State := ⟨czero,blank,push z (push y (push x blank))⟩
def rewind (b : TreeN) := back b (rotor b)
def plan (b : TreeN) (x y z : C) : State :=
    rewind b (rewind b (rewind b (finish x y z)))

theorem reaches (b : TreeN) (x y z : C) :
        run b (rotor b) (plan b x y z) (s (s (s o))) = finish x y z := by
    let T := step b (rotor b)
    change T (T (T (plan b x y z))) = _
    unfold T plan rewind
    rw [step_back b _ (rotor_unit b),step_back b _ (rotor_unit b),step_back b _ (rotor_unit b)]

def pull (b : TreeN) (v y : C) : C := (undo b (rotor b) (v,y)).1

theorem from_outputs (b : TreeN) (x y z : C) :
        (plan b x y z).x = pull b (pull b (pull b czero z) y) x := rfl

theorem pull_rule (b : TreeN) (v y : C) :
        pull b v y = (a b*(M (I (rotor b)) v).1+q b*y.1,
                      a b*(M (I (rotor b)) v).2+q b*y.2) := by
    unfold pull undo mix transpose parallel turn r173RotationMul r173RotationInv rotor
    simp only [neg_mul,neg_neg]

theorem pull_last (b : TreeN) (y : C) : pull b czero y = (q b*y.1,q b*y.2) := by
    rw [pull_rule,cmul_zero]
    unfold czero
    simp only [mul_zero,zero_add]

def first (b : TreeN) (d : Bool) : C :=
    let c := a b*q b
    if d then (c,-c) else (c,c)
def along (d : Bool) (x : F) : C := if d then (-x,x) else (x,x)
def middle (b : TreeN) (d : Bool) : C := along d (q b*q b+ -(a b*a b))
def last (d : Bool) : C := along d 𝟙
def start (b : TreeN) (d : Bool) : State := plan b (first b d) (middle b d) (last d)
def ray (b : TreeN) (d : Bool) : C := if d then (q b*q b,q b*q b) else (q b*q b,-(q b*q b))

theorem middle_rule (b : TreeN) (d : Bool) :
        pull b (pull b czero (last d)) (middle b d) = M (rotor b) (ray b d) := by
    rw [pull_last,pull_rule]
    let A := PE.var o
    let Q := PE.var (s o)
    let T := Q*Q+ -(A*A)
    cases d
    · unfold middle last along ray rotor r173RotationMul r173RotationInv
      simp only [Bool.false_eq_true,ite_false,mul_one,neg_mul]
      apply Prod.ext
      · exact polyCheck_sound (lookup [a b,q b]) (show polyCheck
          (A*(A*Q+ -(-(Q*Q)))+Q*T) (A*(Q*Q)+ -(Q* -(Q*Q))) = true from by decide +kernel)
      · exact polyCheck_sound (lookup [a b,q b]) (show polyCheck
          (A*(-(Q*Q)+A*Q)+Q*T) (Q*(Q*Q)+A* -(Q*Q)) = true from by decide +kernel)
    · unfold middle last along ray rotor r173RotationMul r173RotationInv
      simp only [ite_true,mul_neg,mul_one,neg_mul]
      apply Prod.ext
      · exact polyCheck_sound (lookup [a b,q b]) (show polyCheck
          (A*(-(A*Q)+ -(-(Q*Q)))+ -(Q*T)) (A*(Q*Q)+ -(Q*(Q*Q))) = true from by decide +kernel)
      · exact polyCheck_sound (lookup [a b,q b]) (show polyCheck
          (A*(-(-(Q*Q))+A*Q)+Q*T) (Q*(Q*Q)+A*(Q*Q)) = true from by decide +kernel)

def initial (b : TreeN) : C := (a b*(q b*q b)+a b*(q b*q b),𝟘)

theorem same_source (b : TreeN) (d : Bool) : (start b d).x = initial b := by
    rw [start,from_outputs,middle_rule,pull_rule,cancel_back _ (rotor_unit b)]
    have he : q b*(a b*q b) = a b*(q b*q b) := by
        rw [← mul_assoc,mul_comm (q b) (a b),mul_assoc]
    cases d <;> simp only [first,ray,initial,ite_true,Bool.false_eq_true,ite_false,
        mul_neg,he,neg_add_cancel,add_neg_cancel]

theorem same_tape (b : TreeN) (d : Bool) : (start b d).stored = blank := rfl
theorem finite_input (b : TreeN) (d : Bool) :
        (start b d).inlet = push ((start b d).inlet o) (push ((start b d).inlet (s o))
            (push ((start b d).inlet (s (s o))) blank)) := rfl

theorem terminal (b : TreeN) (d : Bool) :
        run b (rotor b) (start b d) (s (s (s o))) = finish (first b d) (middle b d) (last d) :=
    reaches b _ _ _

theorem first_tick (b : TreeN) (d : Bool) :
        step b (rotor b) (start b d) =
          rewind b (rewind b (finish (first b d) (middle b d) (last d))) :=
    step_back b _ (rotor_unit b) _

theorem second_tick (b : TreeN) (d : Bool) :
        step b (rotor b) (step b (rotor b) (start b d)) =
          rewind b (finish (first b d) (middle b d) (last d)) := by
    rw [first_tick,rewind,step_back b _ (rotor_unit b)]

theorem active_one (b : TreeN) (d : Bool) :
        (step b (rotor b) (start b d)).x = M (rotor b) (ray b d) := by
    rw [first_tick]
    exact middle_rule b d

theorem active_two (b : TreeN) (d : Bool) :
        (step b (rotor b) (step b (rotor b) (start b d))).x = (q b*(last d).1,q b*(last d).2) := by
    rw [second_tick]
    exact pull_last b _

theorem identical_active (b : TreeN) :
        D (step b (rotor b) (start b false)).x = D (step b (rotor b) (start b true)).x ∧
        D (step b (rotor b) (step b (rotor b) (start b false))).x =
        D (step b (rotor b) (step b (rotor b) (start b true))).x := by
    constructor
    · rw [active_one,active_one,r173Rotation_norm_mul,r173Rotation_norm_mul]
      simp only [ray,r173RotationNorm,ite_true,Bool.false_eq_true,ite_false,r67C_id7]
    · rw [active_two,active_two]
      simp only [last,along,r173RotationNorm,ite_true,Bool.false_eq_true,ite_false,mul_neg,neg_mul,neg_neg]

theorem delivered (b : TreeN) (d : Bool) :
        pulse b (rotor b) (start b d) o = first b d ∧
        pulse b (rotor b) (start b d) (s o) = middle b d ∧
        pulse b (rotor b) (start b d) (s (s o)) = last d := by
    refine ⟨?_,?_,?_⟩
    · change (step b (rotor b) (start b d)).stored o = _
      rw [first_tick]
      rfl
    · change (step b (rotor b) (step b (rotor b) (start b d))).stored o = _
      rw [second_tick]
      rfl
    · rw [pulse,terminal]
      rfl

theorem identical_output (b : TreeN) :
        D (first b false) = D (first b true) ∧ D (middle b false) = D (middle b true) ∧
        D (last false) = D (last true) := by
    simp only [first,middle,last,along,r173RotationNorm,ite_true,Bool.false_eq_true,ite_false,r67C_id7,
        and_self]

theorem exclusive (b : TreeN) :
        minus (first b false) = 𝟘 ∧ minus (middle b false) = 𝟘 ∧ minus (last false) = 𝟘 ∧
        plus (first b true) = 𝟘 ∧ plus (middle b true) = 𝟘 ∧ plus (last true) = 𝟘 ∧
        plus (last false) = 𝟙+𝟙 ∧ minus (last true) = 𝟙+𝟙 := by
    have h₁ := split (last false)
    have h₂ := split (last true)
    simp only [last,along,ite_false,Bool.false_eq_true,ite_true,r173RotationNorm,one_mul,
        r67C_id7,minus,plus,add_neg_cancel,neg_add_cancel,zero_mul,add_zero,zero_add] at h₁ h₂
    simp only [minus,plus,first,middle,last,along,ite_false,Bool.false_eq_true,ite_true,
        add_neg_cancel,neg_add_cancel,zero_mul,h₁,h₂,and_self]

end CNNA.ExteriorChoice
