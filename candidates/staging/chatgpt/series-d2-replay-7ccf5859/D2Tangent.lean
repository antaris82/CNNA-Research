import D2Relative
import AngleGlobal

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice
open CNNA.HeldTurns CNNA.HeldBudget CNNA.SeriesD2Scale CNNA.SeriesD2Relative
open CNNA.D2AnglePair CNNA.D2AngleGlobal

namespace CNNA.SeriesD2Tangent

set_option maxHeartbeats 600000

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "T" => EarlyInlet.scaledTime

theorem upper (r x y : F) (k : TreeN) (hr : 𝟙 ≤ r)
        (hb : r*x + -(r*y) ≤ ofQ (eps k)) : x ≤ y + ofQ (eps k) := by
    have ha : (𝟘 : F) ≤ ofQ (eps k) := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg k)
    have he := TreeR.mul_le_mul_of_nonneg_left ha hr
    rw [mul_one,mul_comm (ofQ (eps k))] at he
    have h := TreeR.add_le_add_right (r*y) (TreeR.le_trans hb he)
    rw [add_assoc,neg_add_cancel,add_zero,add_comm (r*ofQ (eps k)),← left_distrib] at h
    apply TreeR.le_of_not_lt
    intro ht
    exact TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left
        (TreeR.lt_of_lt_of_le TreeR.zero_lt_one hr) ht)

theorem cancel_two (r g : TreeN → F) (x : F)
        (hr : ConvergesTo r (𝟙+𝟙))
        (hg : ConvergesTo (fun b => r b * g b) ((𝟙+𝟙)*x)) :
        ConvergesTo g x := by
    have hx := TreeR.converges_mul hr (omegaRealConverges_constant x)
    have h₁ := TreeR.converges_add hg (TreeR.converges_neg hx)
    have h₂ := TreeR.converges_add hx (TreeR.converges_neg hg)
    rw [add_neg_cancel] at h₁ h₂
    intro k
    obtain ⟨i,hi⟩ := hr o
    obtain ⟨j,hj⟩ := h₁ k
    obtain ⟨m,hm⟩ := h₂ k
    refine ⟨TreeN.maxN i (TreeN.maxN j m),?_⟩
    intro b hb
    have hl := (hi b (TreeN.le_of_maxN_le_left hb)).2
    change (𝟙 : F)+𝟙 ≤ r b + ofQ (eps o) at hl
    rw [eps_zero,ofQ_one] at hl
    have he := TreeR.add_le_add_right (-(𝟙 : F)) hl
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at he
    have hd := TreeN.le_of_maxN_le_right hb
    have h₃ := (hj b (TreeN.le_of_maxN_le_left hd)).1
    have h₄ := (hm b (TreeN.le_of_maxN_le_right hd)).1
    rw [zero_add] at h₃ h₄
    exact ⟨upper (r b) (g b) x k he h₃,upper (r b) x (g b) k he h₄⟩

theorem turn_identity (z : C) (hz : G z) :
        (𝟙+z.1) * chord z = (𝟙+𝟙)*(z.2*z.2) := by
    rw [chord_linear z hz]
    let X := PE.var o
    let Y := PE.var (s o)
    let A := PE.one+PE.one
    have h : (𝟙+z.1) * ((𝟙+𝟙) + -((𝟙+𝟙)*z.1)) =
            (𝟙+𝟙)*(z.2*z.2) + (𝟙+𝟙)*(𝟙 + -D z) := by
        change _ = (𝟙+𝟙)*(z.2*z.2) + (𝟙+𝟙)*(𝟙 + -(z.1*z.1+z.2*z.2))
        exact polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
            ((PE.one+X)*(A + -(A*X)))
            (A*(Y*Y) + A*(PE.one + -(X*X+Y*Y))) = true from by decide +kernel)
    rw [show D z = 𝟙 from hz,add_neg_cancel,mul_zero,add_zero] at h
    exact h

def drive (u : C) (w : TreeN → C) (b : TreeN) : TreeN → C :=
    turns u (fun _ => w b)

def factor (n : TreeN → TreeN) (w : TreeN → C) (h : F) (b : TreeN) : F :=
    (h*T b (n b))*(𝟙+(w b).1)

def tangent (n : TreeN → TreeN) (w : TreeN → C) (b : TreeN) : F :=
    natR (n b)*(w b).2

theorem identity (u : C) (w : TreeN → C) (n : TreeN → TreeN) (h : F)
        (hu : G u) (hw : ∀ b, G (w b)) (b : TreeN) :
        factor n w h b * work u (drive u w) n b =
          (𝟙+𝟙)*(h*(tangent n w b * tangent n w b)) := by
    unfold factor work drive tangent
    rw [turns_chords u _ hu,uniform_chords]
    rw [mul_assoc (h*T b (n b)),mul_left_comm (𝟙+(w b).1) (scaleArity b),
        ← mul_assoc (h*T b (n b)),mul_assoc h (T b (n b)),width_time,
        mul_left_comm (𝟙+(w b).1) (natR (n b)),turn_identity (w b) (hw b)]
    rw [mul_assoc h,← mul_assoc (natR (n b)),mul_left_comm (natR (n b)*natR (n b)) (𝟙+𝟙),
        mul_left_comm h (𝟙+𝟙),mul_mul_mul_comm (natR (n b)) (w b).2 (natR (n b))]

theorem work_limit (u : C) (w : TreeN → C) (n : TreeN → TreeN) (τ h θ : F)
        (hu : G u) (hw : ∀ b, G (w b)) (hi : h*τ=𝟙)
        (ht : ConvergesTo (fun b => T b (n b)) τ)
        (hc : ConvergesTo (fun b => (w b).1) 𝟙)
        (hs : ConvergesTo (tangent n w) θ) :
        ConvergesTo (work u (drive u w) n) (h*(θ*θ)) := by
    apply cancel_two (factor n w h)
    · have h₁ := TreeR.converges_mul (omegaRealConverges_constant h) ht
      rw [hi] at h₁
      have h₂ := TreeR.converges_mul h₁
          (TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) hc)
      rw [one_mul] at h₂
      exact h₂
    · have he : (fun b => factor n w h b * work u (drive u w) n b) =
            fun b => (𝟙+𝟙)*(h*(tangent n w b * tangent n w b)) :=
          funext (identity u w n h hu hw)
      rw [he]
      exact TreeR.converges_mul (omegaRealConverges_constant (𝟙+𝟙 : F))
          (TreeR.converges_mul (omegaRealConverges_constant h) (TreeR.converges_mul hs hs))

theorem normalized_limit (u : C) (w : TreeN → C) (n : TreeN → TreeN) (τ h θ : F)
        (hu : G u) (hw : ∀ b, G (w b)) (hi : h*τ=𝟙)
        (ht : ConvergesTo (fun b => T b (n b)) τ)
        (hc : ConvergesTo (fun b => (w b).1) 𝟙)
        (hs : ConvergesTo (tangent n w) θ) :
        ConvergesTo (relative u (drive u w) n)
            (ofQ (inv sixteenQ) * (τ * (oct * oct) + h*(θ*θ))) :=
    relative_limit u (drive u w) n τ (h*(θ*θ)) ht (work_limit u w n τ h θ hu hw hi ht hc hs)

theorem inlet_limit (p : OmegaNode o) (c : CNNA.SixArm.Site) (u x : C)
        (w : TreeN → C) (n : TreeN → TreeN) (τ h θ : F)
        (hu : G u) (hw : ∀ b, G (w b)) (hi : h*τ=𝟙)
        (ht : ConvergesTo (fun b => T b (n b)) τ)
        (hc : ConvergesTo (fun b => (w b).1) 𝟙)
        (hs : ConvergesTo (tangent n w) θ) :
        ConvergesTo (fun b => cost p c b u x (drive u w b) (n b))
            ((ofQ (inv sixteenQ) * (τ * (oct * oct) + h*(θ*θ))) * D x) := by
    have hv : ∀ b j, G (drive u w b j) :=
        fun b => turns_unit u (fun _ => w b) hu (fun _ => hw b)
    have he : (fun b => cost p c b u x (drive u w b) (n b)) =
            fun b => relative u (drive u w) n b * D x :=
        funext (realize p c u x (drive u w) n hu hv)
    rw [he]
    exact TreeR.converges_mul (normalized_limit u w n τ h θ hu hw hi ht hc hs)
        (omegaRealConverges_constant (D x))

end CNNA.SeriesD2Tangent
