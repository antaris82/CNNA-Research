import Geometry

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Contact
local notation "W" => ffDRPProtectedRound
open CNNA.AutoPhase CNNA.Lab
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "T" => ffDRPTrain
local notation "R" => TreeR QStar
local notation "F" => omegaHaarCompletion_reflection
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (p : N)

def U := ffLateralOut p site o
def Q := ffRecordForeign site TreeN.one
def forward := omegaHaarCompletion_responseStep p vis Q
def backward := omegaHaarCompletion_responseStep p Q vis
def coeff := ffRecordSelfAmplitude site TreeN.one
def coupling := omegaRealTwo*((𝟙 + -ffRecordAngle site TreeN.one)*ffRecordAngle site TreeN.one)

theorem angle : ffRecordAngle site TreeN.one = eighth :=
    ff_record_binary_ternary_angle site rfl

theorem constants : coeff = ofQ c ∧ coupling = ofQ d :=
    ff_drp_binary_ternary_coeffs site rfl

theorem incident : P p vis (U p) = U p := ff_buffer_read_same p site.node site.arity site.out o

theorem hit : forward p (U p) = A p (S p coeff (U p)) (S p (-omegaRealTwo) (V p)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold forward vis ffDRPFuelVisible Q U
    rw [r240_mode_step_U_pair p _ _ _ _ z (ff_record_foreign_angle_mode p site TreeN.one (by decide)),
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,neg_mul]
    rfl

theorem across : forward p (V p) = A p (S p coupling (U p)) (S p coeff (V p)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold forward vis ffDRPFuelVisible Q V ffRecordTransverse
    rw [r240_mode_step_Z_pair p _ _ _ _ z (ff_record_foreign_angle_mode p site TreeN.one (by decide)),
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right]
    rfl

theorem fixes : F p vis (U p) = U p := by
    unfold omegaHaarCompletion_reflection
    rw [incident,omegaRealTwo,omegaHaarCompletion_scale_add_scalar,omegaHaarCompletion_scale_one,cancel]

theorem reverseHit : backward p (U p) = A p (S p coeff (U p)) (S p omegaRealTwo (V p)) := by
    have e : backward p (U p) = F p vis (forward p (U p)) := by
        unfold backward forward omegaHaarCompletion_responseStep
        rw [fixes,omegaHaarCompletion_reflection_involution]
    rw [e,hit]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        incident,(internal p).2,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,neg_add,neg_neg]
    rw [show omegaRealTwo*(coeff*B p z (U p)) = coeff*B p z (U p)+coeff*B p z (U p) by
        rw [omegaRealTwo,right_distrib,one_mul],← add_assoc,add_assoc _ _ (-_),add_neg_cancel,add_zero]

theorem sameVisible :
    P p vis (forward p (U p)) = S p (ofQ c) (U p) ∧
    P p vis (backward p (U p)) = S p (ofQ c) (U p) := by
    rw [hit,reverseHit,constants.1]
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        incident,(internal p).2,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,and_self]

theorem halves (x : R) : half*(omegaRealTwo*x) = x := by
    have h : half+half = 𝟙 := by
        unfold half
        rw [← ofQ_add,eps_succ_add o,eps_zero,ofQ_one]
    rw [← mul_assoc,omegaRealTwo,left_distrib,mul_one,h,one_mul]

theorem oppositeZero (x : R) (h : -(omegaRealTwo*x) = omegaRealTwo*x) : x = 𝟘 := by
    have z : omegaRealTwo*(omegaRealTwo*x) = 𝟘 := by
        have r (v : R) : omegaRealTwo*v = v+v := by rw [omegaRealTwo,right_distrib,one_mul]
        rw [r]
        exact (congrArg (fun y => y+omegaRealTwo*x) h.symm).trans (neg_add_cancel _)
    have g := congrArg (fun y => half*(half*y)) z
    rw [halves,halves,mul_zero,mul_zero] at g
    exact g

theorem transverseNorm : E p (V p) = (𝟙 + -ffRecordAngle site TreeN.one)*ffRecordAngle site TreeN.one :=
    ff_record_foreign_transverse_energy p site TreeN.one (by decide)

theorem orderMatters : forward p (U p) ≠ backward p (U p) := by
    intro h
    have e := congrArg (B p (V p)) h
    rw [hit,reverseHit,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,neg_mul] at e
    have z := oppositeZero _ (add_left_cancel e)
    have r := unitV p
    have g := undo normQ normNe 𝟙
    rw [one_mul,← r,z,zero_mul] at g
    exact TreeR.lt_irrefl _ (g ▸ (TreeR.zero_lt_one (K := QStar)) : (𝟙 : R) < 𝟙)

def plane (x : H p) := ∃ a b : R, x = A p (S p a (U p)) (S p b (V p))

structure Metric (G : H p → H p → R) : Prop where
    symm : ∀ x y, G x y = G y x
    add : ∀ x y z, G (A p x y) z = G x z + G y z
    scale : ∀ t x y, G (S p t x) y = t*G x y
    preserves : ∀ x y, plane p x → plane p y → G (forward p x) (forward p y) = G x y

variable {G : H p → H p → R}
theorem adjoint (h : Metric p G) (x : H p) (hx : plane p x) :
    G (forward p x) (U p) = coeff * G (U p) x + omegaRealTwo * G (V p) x := by
    have y : plane p (backward p (U p)) := ⟨_,_,reverseHit p⟩
    have e := h.preserves _ _ hx y
    have r : forward p (backward p (U p)) = U p :=
        omegaHaarCompletion_responseStep_inverse p Q vis _
    rw [r,h.symm x,reverseHit,h.add,h.scale,h.scale] at e
    exact e

theorem rigid (h : Metric p G) :
    G (U p) (V p) = 𝟘 ∧ G (V p) (V p) = E p (V p) * G (U p) (U p) := by
    have hu : plane p (U p) := by
        refine ⟨𝟙,𝟘,?_⟩
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    have hv : plane p (V p) := by
        refine ⟨𝟘,𝟙,?_⟩
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    have e := adjoint p h _ hu
    rw [hit,h.add,h.scale,h.scale,neg_mul,h.symm (V p) (U p)] at e
    have z := oppositeZero _ (add_left_cancel e)
    have f := adjoint p h _ hv
    rw [across,h.add,h.scale,h.scale,h.symm (V p) (U p),z,mul_zero,add_zero,zero_add,
        coupling,← transverseNorm,mul_assoc] at f
    refine ⟨z,?_⟩
    rw [← halves (G (V p) (V p)),← f,halves]

def determinant (G : H p → H p → R) :=
    G (U p) (U p)*G (V p) (V p) + -(G (U p) (V p)*G (V p) (U p))

theorem determinantEnergy (h : Metric p G) :
    determinant p G = E p (S p (G (U p) (U p)) (V p)) := by
    rw [determinant,(rigid p h).1,(rigid p h).2,zero_mul,neg_zero,add_zero,
        omegaHaarCompletion_energy_scale,mul_comm (E p (V p)),mul_assoc]

theorem noLorentz (h : Metric p G) : ¬determinant p G < 𝟘 := by
    rw [determinantEnergy p h]
    exact TreeR.not_lt_of_le (omegaHaarCompletion_energy_nonneg p _)

theorem isolated (x : H p) (h : P p wide x = Z p) :
    forward p x = x ∧ backward p x = x := by
    have e : P p vis x = Z p := by
        rw [← omegaHaarCompletion_reminimize_nested_down p _ _ nested x,h,
            omegaHaarCompletion_reminimize_zero]
    have f : P p Q x = Z p := by
        rw [Q,← omegaHaarCompletion_reminimize_nested_down p _ _ foreignWide x,h,
            omegaHaarCompletion_reminimize_zero]
    have r : F p vis x = F p Q x := by
        unfold omegaHaarCompletion_reflection
        rw [e,f]
    unfold forward backward omegaHaarCompletion_responseStep
    constructor
    · rw [← r,omegaHaarCompletion_reflection_involution]
    · rw [r,omegaHaarCompletion_reflection_involution]

theorem untouched (x : H p) (h : P p feed x = x) :
    forward p x = x ∧ backward p x = x := by
    apply isolated
    rw [← h]
    exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
        (r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node _ _ (by decide)))

theorem noSwitch (n : Nat) :
    let w := start p (n+3)
    let g := Geometry.process p (forward p)
    let r := Geometry.process p (backward p)
    sample p (g (g (g w))) = letterA ∧ sample p (r (r (r w))) = letterA := by
    have eq (f : H p → H p) (h : ∀ x, P p feed x = x → f x = x) :
        let v := start p (n+3)
        let s := Geometry.process p f
        sample p (s (s (s v))) = letterA := by
        have tickF (x t y z m : R) (xs : List R) (v : R × R) (old : List (R × R))
            (j : Nat) (ys : List R) :
            Geometry.process p f (frame p x m (y::z::xs) v old (uniform t (j+1)) ys) =
            frame p z (leftOver x t y) xs (produced x t y) (v::old) (uniform t j) (code m ys) := by
            let a := body p x (y::z::xs) (bank v) old
            have b : bare p a := bodyBare p _ _ _ _
            obtain ⟨i,d,k⟩ := unpack p _ (cellQuiet p a b m) (uniform t (j+1)) ys
            unfold Geometry.process frame
            dsimp only [a] at i d k ⊢
            rw [k,i,d,uniform,mouthExact,residueExact p _ (bodyBare p _ _ _ _),
                (exchange p _ (bodyBare p _ _ _ _).2 m t).2,takeSeven,h _ (feedFixed p _ _),putSeven,advance]
            rfl
        dsimp only [start,pulses,port]
        rw [tickF,tickF,tickF,observed,twoSigns.1]
    exact ⟨eq _ (fun x h => (untouched p x h).1),eq _ (fun x h => (untouched p x h).2)⟩

theorem arrival (j : TreeN) :
    UnaryPath.iterate (ffRecordMixedStep p site TreeN.one) (TreeN.succ (TreeN.succ j))
        (ffLateralIn p site j) =
    A p (S p (ofQ c) (ffLateralOut p site TreeN.one)) (S p (-omegaRealTwo) (V p)) := by
    change ffRecordMixedStep p site TreeN.one (UnaryPath.iterate _ _ _) = _
    rw [path,ff_record_mixed_mouth_decomposition p site TreeN.one (by decide),
        (ff_drp_binary_ternary_coeffs site rfl).1]
    rfl

def axis := ffLateralIn p rail o
def signedPair (x y : H p) := omegaRealTwo*(B p (axis p) x * B p (axis p) y) + -(B p x y)

theorem axisFixed : forward p (axis p) = axis p ∧ backward p (axis p) = axis p :=
    untouched p _ (ff_buffer_read_same p rail.node rail.arity rail.inlet o)

theorem signedInvariant (x y : H p) :
    signedPair p (forward p x) (forward p y) = signedPair p x y ∧
    signedPair p (backward p x) (backward p y) = signedPair p x y := by
    have r (f : H p → H p) (fix : f (axis p) = axis p)
        (iso : ∀ a b, B p (f a) (f b) = B p a b) :
        signedPair p (f x) (f y) = signedPair p x y := by
        have h (z : H p) : B p (axis p) (f z) = B p (axis p) z := by
            have u := iso (axis p) z
            rw [fix] at u
            exact u
        rw [signedPair,signedPair,h,h,iso]
    exact ⟨r _ (axisFixed p).1 (omegaHaarCompletion_responseStep_pair p vis Q),
        r _ (axisFixed p).2 (omegaHaarCompletion_responseStep_pair p Q vis)⟩

theorem spacePart (x y : H p) (h : P p wide x = x) :
    signedPair p x y = -(B p x y) := by
    have e : B p (axis p) x = 𝟘 := by
        have f : P p feed (axis p) = axis p := ff_buffer_read_same p rail.node rail.arity rail.inlet o
        rw [← f,omegaHaarCompletion_reminimize_selfAdjoint,(wideQuiet p x h).2.1,
            omegaHaarCompletion_pair_zero_right]
    rw [signedPair,e,zero_mul,mul_zero,zero_add]

theorem signature :
    signedPair p (axis p) (axis p) = 𝟙 ∧ signedPair p (U p) (U p) = -𝟙 ∧
    signedPair p (V p) (V p) = -ofQ normQ ∧ signedPair p (U p) (V p) = 𝟘 := by
    have t : B p (axis p) (axis p) = 𝟙 :=
        (ff_buffer_arm_gram p rail.node rail.arity rail.inlet).1 o
    have u : B p (U p) (U p) = 𝟙 :=
        (ff_buffer_arm_gram p site.node site.arity site.out).1 o
    have w := omegaHaarCompletion_reminimize_nested_up p _ _ nested (U p)
    rw [incident] at w
    have e := transverseOrth p (U p) (w.trans (incident p).symm)
    rw [spacePart p _ _ w,spacePart p _ _ w,spacePart p _ _ (internal p).1,
        u,unitV,e,neg_zero,signedPair,t,one_mul,mul_one,omegaRealTwo,add_assoc,add_neg_cancel,add_zero]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem orientation (x : H p) :
    B p (axis p) (forward p x) = B p (axis p) x ∧
    B p (axis p) (backward p x) = B p (axis p) x := by
    have e : B p (forward p (axis p)) (forward p x) = B p (axis p) x :=
        omegaHaarCompletion_responseStep_pair p vis Q _ _
    have f : B p (backward p (axis p)) (backward p x) = B p (axis p) x :=
        omegaHaarCompletion_responseStep_pair p Q vis _ _
    rw [(axisFixed p).1] at e
    rw [(axisFixed p).2] at f
    exact ⟨e,f⟩

def futureNull (x : H p) := signedPair p x x = 𝟘 ∧ 𝟘 < B p (axis p) x

theorem cone (x : H p) :
    (futureNull p (forward p x) ↔ futureNull p x) ∧
    (futureNull p (backward p x) ↔ futureNull p x) := by
    unfold futureNull
    rw [(signedInvariant p x x).1,(signedInvariant p x x).2,
        (orientation p x).1,(orientation p x).2]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem ray : futureNull p (A p (axis p) (U p)) := by
    have t : B p (axis p) (axis p) = 𝟙 :=
        (ff_buffer_arm_gram p rail.node rail.arity rail.inlet).1 o
    have u : B p (U p) (U p) = 𝟙 :=
        (ff_buffer_arm_gram p site.node site.arity site.out).1 o
    have w := omegaHaarCompletion_reminimize_nested_up p _ _ nested (U p)
    rw [incident] at w
    have e : B p (axis p) (U p) = 𝟘 := by
        have f : P p feed (axis p) = axis p := ff_buffer_read_same p rail.node rail.arity rail.inlet o
        rw [← f,omegaHaarCompletion_reminimize_selfAdjoint,(wideQuiet p _ w).2.1,
            omegaHaarCompletion_pair_zero_right]
    unfold futureNull signedPair
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p (U p) (axis p),
        e,t,u,add_zero,zero_add,mul_one,mul_one,omegaRealTwo,add_neg_cancel]
    exact ⟨rfl,TreeR.zero_lt_one⟩

theorem notScalar (t : R) : forward p (U p) ≠ S p t (U p) := by
    intro h
    have w := omegaHaarCompletion_reminimize_nested_up p _ _ nested (U p)
    rw [incident] at w
    have e := transverseOrth p (U p) (w.trans (incident p).symm)
    have r := congrArg (B p (V p)) h
    rw [hit,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p (V p) (U p),e,mul_zero,mul_zero,zero_add,neg_mul] at r
    have g := congrArg (fun x : R => half*(-x)) r
    rw [neg_neg,halves,neg_zero,mul_zero] at g
    have z := undo normQ normNe 𝟙
    rw [one_mul,← unitV p,g,zero_mul] at z
    exact TreeR.lt_irrefl _ (z ▸ (TreeR.zero_lt_one (K := QStar)) : (𝟙 : R) < 𝟙)

end CNNA.Contact
