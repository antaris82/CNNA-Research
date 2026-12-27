import TimeControl
import CriticalBoundary

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge
open CNNA.JointTransport CNNA.CriticalSplit

namespace CNNA.CriticalReception

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "c" => ffRecordSelfAmplitude apparatus u
variable (p : OmegaNode o)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def contrast : QStar := (qc*qc)*(qc*qc)

local notation "ε" => (eps : TreeN → QStar)
local notation "two" => s u
local notation "four" => s (s two)

theorem square : qc*qc = ε u + ε four := by
    have hc : qc = ε two + -𝟙 := by
        unfold qc halfPower
        rw [right_distrib,one_mul,eps_succ_add]
    have h : (𝟙 : QStar) + -(ε two + ε two) = ε u := by
        rw [eps_succ_add]
        have e : ε u + ε u = 𝟙 := CNNA.PaperFNativeBinary.half_double
        rw [← e,add_assoc,add_neg_cancel,add_zero]
    have e : (ε two + -𝟙)*(ε two + -𝟙) = 𝟙 + -(ε two + ε two) + ε two*ε two := by
        let X := PE.var o
        exact polyCheck_sound (lookup [ε two]) (show polyCheck
            ((X + -PE.one)*(X + -PE.one)) (PE.one + -(X+X) + X*X) = true from by decide +kernel)
    rw [hc,e,h,← eps_add]
    rfl

theorem dyadic : contrast = ε two + (ε four + ε (four+four)) := by
    have h : ε u + ε u = 𝟙 := CNNA.PaperFNativeBinary.half_double
    have e : (ε u + ε four)*(ε u + ε four) =
        ε u*ε u + ((ε u + ε u)*ε four + ε four*ε four) := by
        let X := PE.var o
        let Y := PE.var u
        exact polyCheck_sound (lookup [ε u,ε four]) (show polyCheck
            ((X+Y)*(X+Y)) (X*X + ((X+X)*Y + Y*Y)) = true from by decide +kernel)
    rw [contrast,square,e,h,one_mul,← eps_add,← eps_add]
    rfl

theorem subcritical : contrast < rho u := by
    have h : ε u = rho u := by
        apply TField.mul_left_cancel' (LocalStar.ne_zero_of_pos (omegaNoteArity_positive u))
        change (𝟙 + (𝟙 + 𝟘)) * ε u = gWordRatio u (rho u)
        rw [add_zero,right_distrib,one_mul,critical]
        exact CNNA.PaperFNativeBinary.half_double
    have hs : ε (four+four) < ε four :=
        TOField.lt_trans (eps_succ_lt _) (TOField.lt_trans (eps_succ_lt _)
            (TOField.lt_trans (eps_succ_lt _) (eps_succ_lt _)))
    have hd := TOField.add_lt_add_left (ε four) hs
    rw [eps_succ_add] at hd
    have hh := TOField.add_lt_add_left (ε two) (TOField.lt_trans hd (eps_succ_lt _))
    rw [eps_succ_add] at hh
    rw [dyadic,← h]
    exact hh

def powerAt (k n j : TreeN) := intensity p (world p k n) (world p k n) j

theorem actual_ratio (k n : TreeN) :
    powerAt p k n (s n) = ofQ contrast * powerAt p k n n := by
    unfold powerAt
    rw [(amplitudes p k n).1,(amplitudes p k n).2,level_exact,contrast,
        ofQ_mul,ofQ_mul,← site_c,left_distrib]
    simp only [mul_assoc]

theorem different (k n : TreeN) :
    powerAt p k n (s n) < ofQ (rho u) * powerAt p k n n := by
    have h : 𝟘 < powerAt p k n n := by
        unfold powerAt
        rw [(amplitudes p k n).1]
        have h1 := TreeR.add_lt_add_right (-c) site_bounds.2.1
        rw [add_neg_cancel,zero_add] at h1
        have h2 := TreeR.mul_pos h1 h1
        rw [neg_mul,mul_neg,neg_neg] at h2
        have hh := TreeR.add_lt_add_right (c*c) h2
        rw [zero_add] at hh
        exact TreeR.lt_trans h2 hh
    rw [actual_ratio,mul_comm (ofQ contrast),mul_comm (ofQ (rho u))]
    exact TreeR.mul_lt_mul_of_pos_left h (ofQ_lt_ofQ subcritical)

theorem blind (k l n m : TreeN) :
    powerAt p k n n = powerAt p l m m ∧ powerAt p k n (s n) = powerAt p l m (s m) := by
    exact ⟨(amplitudes p k n).1.trans (amplitudes p l m).1.symm,
        (amplitudes p k n).2.trans (amplitudes p l m).2.symm⟩

theorem phase_loss (k l n m i j : TreeN) (b d : Bool)
    (h : mark p (world p k n) b i) (r : mark p (world p l m) d j)
    (f : F → F → F × F)
    (hx : f (powerAt p k n n) (powerAt p k n (s n)) = readingsAt p (world p k n) i)
    (hy : f (powerAt p l m m) (powerAt p l m (s m)) = readingsAt p (world p l m) j)
    (he : i = j) : k = l := by
    rw [(blind p k l n m).1,(blind p k l n m).2,hy] at hx
    exact ((identify_both p k l n m i j b d h r).mp ⟨he,hx.symm⟩).2

end CNNA.CriticalReception
