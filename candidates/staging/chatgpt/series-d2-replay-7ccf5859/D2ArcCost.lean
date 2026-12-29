import D2Arc
import D2Tangent

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice
open CNNA.HeldTurns CNNA.HeldBudget CNNA.SeriesD2Scale CNNA.SeriesD2Relative
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.SeriesD2Arc

namespace CNNA.SeriesD2ArcCost

set_option maxHeartbeats 600000

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "T" => EarlyInlet.scaledTime
local notation "R" => CNNA.SeriesD2Relative.relative
local notation "steps" => CNNA.D2AngleDyadic.count
local infix:50 " ≤ₚ " => TreeN.PathLE

def Escapes (b : TreeN → TreeN) : Prop :=
    ∀ j, ∃ l, ∀ k, l ≤ₚ k → j ≤ₚ b k

theorem restrict_limit (b : TreeN → TreeN) (hb : Escapes b) {g : TreeN → F} {a : F}
        (h : ConvergesTo g a) : ConvergesTo (fun j => g (b j)) a := by
    intro k
    obtain ⟨l,hl⟩ := h k
    obtain ⟨m,hm⟩ := hb l
    exact ⟨m,fun j hj => hl _ (hm j hj)⟩

def row (u w : C) (_ : TreeN) : TreeN → C := turns u (fun _ => w)

def scaled (u w : C) (n b : TreeN) : F := work u (row u w) (fun _ => n) b

def relativeCost (u w : C) (n b : TreeN) : F := R u (row u w) (fun _ => n) b

theorem scale_identity (u w : C) (n b : TreeN) (hu : G u) :
        T b n * scaled u w n b = natR n * natR n * chord w := by
    unfold scaled work row
    rw [turns_chords u _ hu,uniform_chords,← mul_assoc,width_time,← mul_assoc]

theorem cost_identity (u w : C) (n b : TreeN) :
        relativeCost u w n b =
          CNNA.SeriesD2Relative.back b * (T b n * (rate b * rate b) + cl104A b * scaled u w n b) := by
    unfold relativeCost scaled
    change R u (row u w) (fun _ => n) b =
        CNNA.SeriesD2Relative.back b * (bare (fun _ => n) b + cl104A b * work u (row u w) (fun _ => n) b)
    rw [← normalize,← mul_assoc,mul_comm (CNNA.SeriesD2Relative.back b),cancel_den,one_mul]

theorem cost_limit (u : C) (w : TreeN → C) (n b : TreeN → TreeN) (τ h A : F)
        (hu : G u) (hb : Escapes b) (hi : h*τ=𝟙)
        (ht : ConvergesTo (fun j => T (b j) (n j)) τ)
        (he : ConvergesTo (fun j => natR (n j) * natR (n j) * chord (w j)) A) :
        ConvergesTo (fun j => relativeCost u (w j) (n j) (b j))
          (ofQ (inv sixteenQ) * (τ * (oct * oct) + h*A)) := by
    have hs : ConvergesTo (fun j => scaled u (w j) (n j) (b j)) (h*A) := by
        apply CNNA.SeriesD2Tangent.cancel_two (fun j => (𝟙+𝟙)*(h*T (b j) (n j)))
        · have hh := TreeR.converges_mul (omegaRealConverges_constant h) ht
          rw [hi] at hh
          have hd := TreeR.converges_add hh hh
          simp only [right_distrib,one_mul]
          exact hd
        · have hx : (fun j => (𝟙+𝟙)*(h*T (b j) (n j)) * scaled u (w j) (n j) (b j)) =
                fun j => (𝟙+𝟙)*(h*(natR (n j) * natR (n j) * chord (w j))) := by
              funext j
              rw [mul_assoc,mul_assoc h,scale_identity u _ _ _ hu]
          rw [hx]
          exact TreeR.converges_mul (omegaRealConverges_constant (𝟙+𝟙 : F))
              (TreeR.converges_mul (omegaRealConverges_constant h) he)
    have hr := restrict_limit b hb rate_limit
    have hc := TreeR.converges_mul (restrict_limit b hb back_limit)
        (TreeR.converges_add (TreeR.converges_mul ht (TreeR.converges_mul hr hr))
        (TreeR.converges_mul (restrict_limit b hb amplitude_limit) hs))
    rw [one_mul] at hc
    simp only [cost_identity]
    exact hc

theorem dyadic_cost (i : Bool) (z u : C) (b k : TreeN → TreeN) (τ h : F)
        (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) (hu : G u)
        (hb : Escapes b) (hk : Escapes k) (hi : h*τ=𝟙)
        (ht : ConvergesTo (fun j => T (b j) (steps (s (k j)))) τ) :
        ∃ A, ConvergesTo (energy i z) A ∧
          ConvergesTo (fun j =>
              relativeCost u (rootAt i z (s (k j))) (steps (s (k j))) (b j))
            (ofQ (inv sixteenQ) * (τ * (oct * oct) + h*A)) := by
    obtain ⟨A,hA⟩ := CNNA.SeriesD2Arc.limit_exists i z hz hs
    exact ⟨A,hA,cost_limit u (fun j => rootAt i z (s (k j))) (fun j => steps (s (k j)))
        b τ h A hu hb hi ht (restrict_limit k hk hA)⟩

theorem inlet (p : OmegaNode o) (c : CNNA.SixArm.Site) (u x w : C) (n b : TreeN)
        (hu : G u) (hw : G w) :
        cost p c b u x (turns u (fun _ => w)) n = relativeCost u w n b * D x :=
    realize p c u x (row u w) (fun _ => n) hu
        (fun _ => turns_unit u (fun _ => w) hu (fun _ => hw)) b

end CNNA.SeriesD2ArcCost
