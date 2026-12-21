import Phase3_0250.CL160NativeOutletLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
namespace CNNA.JointStep

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "D" => r173RotationNorm
local notation "P" => r240Powers
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival

def rotor (b : TreeN) : C := (cl104A b,cl104Beta b)

theorem rotor_unit (b : TreeN) : r173RotationUnit (rotor b) := by
    change cl104A b*cl104A b+cl104Beta b*cl104Beta b = 𝟙
    rw [add_comm,cl104_beta_sq]

def transpose (v : C × C) : C × C := ((v.1.1,v.2.1),(v.1.2,v.2.2))
def total (v : C × C) : F := D v.1+D v.2
def parallel (u : C) (v : C × C) : C × C := (M u v.1,M u v.2)
def mix (u : C) (v : C × C) : C × C := transpose (parallel u (transpose v))
def turn (u : C) (v : C × C) : C × C := (M u v.1,v.2)

theorem transpose_twice (v : C × C) : transpose (transpose v) = v := rfl
theorem total_transpose (v : C × C) : total (transpose v) = total v :=
    add_add_add_comm _ _ _ _

theorem mix_total (u : C) (hu : r173RotationUnit u) (v : C × C) :
        total (mix u v) = total v := by
    change D u = 𝟙 at hu
    rw [mix,total_transpose]
    change D (M u (transpose v).1)+D (M u (transpose v).2) = _
    rw [r173Rotation_norm_mul,r173Rotation_norm_mul,hu,one_mul,one_mul]
    exact total_transpose v

theorem cancel_turn (u : C) (hu : r173RotationUnit u) (z : C) :
        M u (M (I u) z) = z := by
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_inv u hu,r173Rotation_mul_comm,r173Rotation_mul_one]

theorem cancel_back (u : C) (hu : r173RotationUnit u) (z : C) :
        M (I u) (M u z) = z := by
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (I u),r173Rotation_mul_inv u hu,
        r173Rotation_mul_comm,r173Rotation_mul_one]

theorem mix_back (u : C) (hu : r173RotationUnit u) (v : C × C) :
        mix (I u) (mix u v) = v := by
    unfold mix
    rw [transpose_twice]
    unfold parallel
    dsimp only
    rw [cancel_back u hu,cancel_back u hu,transpose_twice]

theorem mix_forward (u : C) (hu : r173RotationUnit u) (v : C × C) :
        mix u (mix (I u) v) = v := by
    unfold mix
    rw [transpose_twice]
    unfold parallel
    dsimp only
    rw [cancel_turn u hu,cancel_turn u hu,transpose_twice]

def collision (b : TreeN) (u : C) (v : C × C) : C × C := turn u (mix (rotor b) v)
def undo (b : TreeN) (u : C) (v : C × C) : C × C := mix (I (rotor b)) (turn (I u) v)

theorem undo_collision (b : TreeN) (u : C) (hu : r173RotationUnit u) (v : C × C) :
        undo b u (collision b u v) = v := by
    unfold undo collision turn
    dsimp only
    rw [cancel_back u hu]
    exact mix_back (rotor b) (rotor_unit b) v

theorem collision_undo (b : TreeN) (u : C) (hu : r173RotationUnit u) (v : C × C) :
        collision b u (undo b u v) = v := by
    rw [collision,undo,mix_forward (rotor b) (rotor_unit b)]
    unfold turn
    dsimp only
    rw [cancel_turn u hu]

theorem collision_total (b : TreeN) (u : C) (hu : r173RotationUnit u) (v : C × C) :
        total (collision b u v) = total v := by
    change D u = 𝟙 at hu
    unfold collision turn total
    dsimp only
    rw [r173Rotation_norm_mul,hu,one_mul]
    exact mix_total (rotor b) (rotor_unit b) v

abbrev Stream := TreeN → C
def tailS (f : Stream) : Stream := fun k => f (s k)
def push (z : C) (f : Stream) : Stream
    | [] => z
    | _::k => f k

theorem tail_push (z : C) (f : Stream) : tailS (push z f) = f := rfl
theorem head_push (z : C) (f : Stream) : push z f o = z := rfl
theorem push_tail (f : Stream) : push (f o) (tailS f) = f := by
    funext k
    cases k with
    | nil => rfl
    | cons d k => cases d; rfl

structure State where
    x : C
    inlet : Stream
    stored : Stream

def step (b : TreeN) (u : C) (w : State) : State :=
    let v := collision b u (w.x,w.inlet o)
    ⟨v.1,tailS w.inlet,push v.2 w.stored⟩

def back (b : TreeN) (u : C) (w : State) : State :=
    let v := undo b u (w.x,w.stored o)
    ⟨v.1,push v.2 w.inlet,tailS w.stored⟩

theorem rejoin (v : C × C) : (v.1,v.2) = v := rfl

theorem step_back (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) :
        step b u (back b u w) = w := by
    unfold step back
    dsimp only
    rw [head_push,tail_push,rejoin,collision_undo b u hu]
    dsimp only
    rw [push_tail]

theorem back_step (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) :
        back b u (step b u w) = w := by
    unfold step back
    dsimp only
    rw [head_push,tail_push,rejoin,undo_collision b u hu]
    dsimp only
    rw [push_tail]

theorem one_tick_balance (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) :
        D (step b u w).x+D ((step b u w).stored o) = D w.x+D (w.inlet o) :=
    collision_total b u hu (w.x,w.inlet o)

theorem older (b : TreeN) (u : C) (w : State) (j : TreeN) :
        (step b u w).stored (s j) = w.stored j := rfl

theorem approaching (b : TreeN) (u : C) (w : State) (j : TreeN) :
        (step b u w).inlet j = w.inlet (s j) := rfl

def run (b : TreeN) (u : C) (w : State) : TreeN → State
    | [] => w
    | _::n => step b u (run b u w n)

def quiet (w : State) : Prop := ∀ j, w.inlet j = czero
def prepare (x : C) : State := ⟨x, fun _ => czero, fun _ => czero⟩

theorem quiet_prepare (x : C) : quiet (prepare x) := fun _ => rfl

theorem quiet_run (b : TreeN) (u : C) (w : State) (hw : quiet w) (n : TreeN) :
        quiet (run b u w n) := by
    induction n with
    | nil => exact hw
    | cons d n ih =>
        cases d
        intro j
        exact ih (s j)

theorem clean_mix (b : TreeN) (x : C) :
        mix (rotor b) (x,czero) = (M (creal (cl104A b)) x,M (creal (cl104Beta b)) x) := by
    unfold mix transpose parallel r173RotationMul rotor czero creal
    simp only [zero_mul,mul_zero,neg_zero,add_zero,zero_add]

theorem clean_step (b : TreeN) (u : C) (w : State) (h : quiet w) :
        (step b u w).x = M (M (creal (cl104A b)) u) w.x ∧
        (step b u w).stored o = M (creal (cl104Beta b)) w.x := by
    unfold step collision turn
    dsimp only
    rw [h o,clean_mix,head_push]
    dsimp only
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm u]
    exact ⟨rfl,rfl⟩

theorem orbit (b : TreeN) (u : C) (w : State) (hw : quiet w) (n : TreeN) :
        (run b u w n).x = M (creal (cl104Pow (cl104A b) n)) (outletPhase w.x u n) := by
    have hc : (run b u w n).x = M (P (M (creal (cl104A b)) u) n) w.x := by
        induction n with
        | nil =>
            change w.x = M U w.x
            rw [r173Rotation_mul_comm,r173Rotation_mul_one]
        | cons d k ih =>
            cases d
            change (step b u (run b u w k)).x = M (P _ (s k)) w.x
            rw [(clean_step b u _ (quiet_run b u w hw k)).1,ih,r240_power_succ,r173Rotation_mul_assoc (M (creal (cl104A b)) u) (P _ k) w.x]
    rw [hc,power_mul,power_real,r173Rotation_mul_assoc,r173Rotation_mul_comm (P u n),outletPhase]

def pulse (b : TreeN) (u : C) (w : State) (k : TreeN) : C := (run b u w (s k)).stored o

theorem emission (b : TreeN) (u : C) (w : State) (hw : quiet w) (k : TreeN) :
        pulse b u w k =
        M (creal (cl104Beta b*cl104Pow (cl104A b) k)) (outletPhase w.x u k) := by
    change (step b u (run b u w k)).stored o = _
    rw [(clean_step b u _ (quiet_run b u w hw k)).2,orbit b u w hw,
        ← r173Rotation_mul_assoc,← creal_mul]

theorem protected_pulse (b : TreeN) (u : C) (w : State) (k j : TreeN) :
        (run b u w (j ++ s k)).stored j = pulse b u w k := by
    induction j with
    | nil => rfl
    | cons d j ih => cases d; exact ih

theorem pulse_scale (b k : TreeN) :
        (cl104Beta b*cl104Pow (cl104A b) k)*(cl104Beta b*cl104Pow (cl104A b) k) =
        outletMass (R b) k := by
    have hp : cl104Pow (R b) k = cl104Pow (cl104A b) k*cl104Pow (cl104A b) k := by
        induction k with
        | nil => exact (mul_one (𝟙 : F)).symm
        | cons d n ih =>
            cases d
            change cl104Pow (R b) (s n) = cl104Pow (cl104A b) (s n)*cl104Pow (cl104A b) (s n)
            rw [cl104_pow_succ,cl104_pow_succ,ih,mul_mul_mul_comm (cl104A b) (cl104Pow (cl104A b) n) (cl104A b)]
            rfl
    rw [mul_mul_mul_comm (cl104Beta b) (cl104Pow (cl104A b) k) (cl104Beta b),cl104_beta_sq_rational,
        outletMass,hp,native_outlet_emission_factor]

def plus (z : C) : F := ((z.1+z.2)*(z.1+z.2))*c109Half
def minus (z : C) : F := ((z.1+ -z.2)*(z.1+ -z.2))*c109Half

theorem split (z : C) : plus z+minus z = D z := register_quadratic_pythagoras _ _

theorem scale_plus (t : F) (z : C) : plus (M (creal t) z) = (t*t)*plus z := by
    rw [creal_scale]
    change ((t*z.1+t*z.2)*(t*z.1+t*z.2))*c109Half = _
    rw [← left_distrib,mul_mul_mul_comm t (z.1+z.2) t,mul_assoc]
    rfl

theorem scale_minus (t : F) (z : C) : minus (M (creal t) z) = (t*t)*minus z := by
    rw [creal_scale]
    change ((t*z.1+ -(t*z.2))*(t*z.1+ -(t*z.2)))*c109Half = _
    rw [← mul_neg,← left_distrib,mul_mul_mul_comm t (z.1+ -z.2) t,mul_assoc]
    rfl

theorem both_scores (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State)
        (hw : quiet w) (hx : r173RotationUnit w.x) (k : TreeN) :
        plus (pulse b u w k) = outletMass (R b) k * responseWeight (outletPhase w.x u k) ∧
        minus (pulse b u w k) = outletMass (R b) k * complementaryWeight (outletPhase w.x u k) := by
    have hv := outlet_phase_unit w.x u hx hu k
    rw [emission b u w hw,scale_plus,scale_minus,pulse_scale,
        rotating_register_weight _ hv,rotating_complementary_weight _ hv]
    exact ⟨rfl,rfl⟩

def book (f : C → F) (b : TreeN) (u : C) (w : State) (n : TreeN) : F :=
    sumRL (omegaChildPrefix n) (fun k => f (pulse b u w k))

theorem sampling (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State)
        (hw : quiet w) (hx : r173RotationUnit w.x) (n : TreeN) :
        book plus b u w n = leftSum b w.x u n ∧ book minus b u w n = rightSum b w.x u n :=
    ⟨sumRL_congr _ (fun k _ => (both_scores b u hu w hw hx k).1),
     sumRL_congr _ (fun k _ => (both_scores b u hu w hw hx k).2)⟩

theorem persistent_two (b : TreeN) (u : C) (hu : r173RotationUnit u) (n : TreeN) :
        𝟘 < outletMass (R b) o*c109Half ∧
        outletMass (R b) o*c109Half ≤ book plus b u (prepare U) (s n) ∧
        outletMass (R b) o*c109Half ≤ book minus b u (prepare U) (s n) := by
    obtain ⟨hl,hr⟩ := sampling b u hu (prepare U) (quiet_prepare U) r173Rotation_one_unit (s n)
    rw [hl,hr]
    exact both_registers_positive b u hu n

end CNNA.JointStep
