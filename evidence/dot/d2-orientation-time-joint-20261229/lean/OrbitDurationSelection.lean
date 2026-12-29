import PhaseOrbitOrientation
import NativeResponseOrientation
import TimeSelection
import OrbitClockObstruction

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2RadianSymmetry CNNA.D2RadianNorm CNNA.D2TimeOpt
open CNNA.D2PhaseOrbitOrientation CNNA.D2TimeSelection CNNA.D2NativeResponseOrientation
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit LocalStar.SComplex
open CNNA.PaperEWaiting.RealAngle CNNA.SeriesD2Arc CNNA.SeriesD2ArcCost CNNA.SeriesD2Scale
namespace CNNA.OrbitDurationSelection
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq QStar × CSeq QStar
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => TreeN.PathLT
local notation "gd" => D2AngleGlobal.ground
local notation "T" => CNNA.EarlyInlet.scaledTime
local notation "E" => CNNA.NativeEuler.ExpNeg

theorem positive_orbit_endpoint (k : TreeN) : (endpoint (s k)).1 < 𝟙 := by
    apply CNNA.PaperELag.inside
    change (CNNA.PaperETemporal.z (s k)).1*(CNNA.PaperETemporal.z (s k)).1 < 𝟙
    rw [← CNNA.PaperELag.square_cos (s k)]
    exact CNNA.PaperELag.cos_interior k

theorem orbit_selected_time (c₀ : Child (r248Arity o)) (k : TreeN) (u : C) (hu : G u) :
    let z := endpoint (s k)
    let θ := pi*normalizedAngle z.1
    ∃ τ h : F, 𝟘<τ ∧ 𝟘<h ∧ h*τ=𝟙 ∧ oct*τ=θ ∧
      (∀ τ' h' : F, 𝟘<τ' → h'*τ'=𝟙 →
        θ≤price τ' h' θ ∧ (price τ' h' θ=θ ↔ τ'=τ)) ∧
      ∃ n : TreeN → TreeN, (∀ b, P o (n b)) ∧
      ConvergesTo (fun b => T b (n b)) τ ∧
      ∃ w : TreeN → C, (∀ b, G (w b) ∧ ref (w b) (n b)=z ∧
          ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v (n b)=z →
             chordSum U (fun _ => w b) (n b) ≤ chordSum U v (n b)) ∧
      ConvergesTo (fun b => relativeCost u (w b) (n b) b) θ ∧
      (∀ (p : OmegaNode o) (c : CNNA.SixArm.Site) (x : C),
         ConvergesTo (fun b => cost p c b u x (turns u (fun _ => w b)) (n b)) (θ*D x)) ∧
      ∃ y, E (θ+θ) y ∧ ConvergesTo (fun b => cl104Pow (nativeOutletSurvival b) (n b)) y := by
    have hz := name_unit c₀ (s k)
    have hs := name_compatible (s k)
    have ha : (value (endpointName (s k))).1 < 𝟙 := by
      rw [endpoint_val]
      exact positive_orbit_endpoint k
    have h := endpoint_selected_duration (direction (s k)) (endpointName (s k)) hz hs ha u hu
    change ∃ τ h : F, _ at h
    rw [endpoint_val] at h
    exact h

def SelectedTime (z u : C) : Prop :=
    let θ := pi*normalizedAngle z.1
    ∃ τ h : F, 𝟘<τ ∧ 𝟘<h ∧ h*τ=𝟙 ∧ oct*τ=θ ∧
      (∀ τ' h' : F, 𝟘<τ' → h'*τ'=𝟙 →
        θ≤price τ' h' θ ∧ (price τ' h' θ=θ ↔ τ'=τ)) ∧
      ∃ n : TreeN → TreeN, (∀ b, P o (n b)) ∧
      ConvergesTo (fun b => T b (n b)) τ ∧
      ∃ w : TreeN → C, (∀ b, G (w b) ∧ ref (w b) (n b)=z ∧
          ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v (n b)=z →
             chordSum U (fun _ => w b) (n b) ≤ chordSum U v (n b)) ∧
      ConvergesTo (fun b => relativeCost u (w b) (n b) b) θ ∧
      (∀ (p : OmegaNode o) (c : CNNA.SixArm.Site) (x : C),
         ConvergesTo (fun b => cost p c b u x (turns u (fun _ => w b)) (n b)) (θ*D x)) ∧
      ∃ y, E (θ+θ) y ∧ ConvergesTo (fun b => cl104Pow (nativeOutletSurvival b) (n b)) y

theorem strict_direction_real_lt (i : Bool) (z : C) (hz : G z) (hs : 𝟘<gd i z (s o)) : z.1<𝟙 := by
    apply CNNA.PaperELag.inside
    have hh := TreeR.mul_pos hs hs
    rw [ground_first_square] at hh
    have hp := TreeR.add_lt_add_right (z.1*z.1) hh
    rw [zero_add,add_comm (z.2*z.2),show z.1*z.1+z.2*z.2=𝟙 from hz] at hp
    exact hp

theorem strict_direction_selected (i : Bool) (z u : C) (hz : G z) (hs : 𝟘<gd i z (s o)) (hu : G u) :
        SelectedTime z u := by
    obtain ⟨a,ha⟩ := TreeR.exists_rep z.1
    obtain ⟨b,hb⟩ := TreeR.exists_rep z.2
    let t : N := (a,b)
    have ht : value t=z := Prod.ext ha hb
    have hzt : G (value t) := by rw [ht]; exact hz
    have hst : 𝟘≤gd i (value t) (s o) := by rw [ht]; exact TreeR.le_of_lt hs
    have hlt : (value t).1<𝟙 := by rw [ht]; exact strict_direction_real_lt i z hz hs
    have h := endpoint_selected_duration i t hzt hst hlt u hu
    change SelectedTime (value t) u at h
    rwa [ht] at h

theorem path_selected_time (p : OmegaNode o) (b d : TreeN) (h : P b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (u : C) (hu : G u) :
        SelectedTime (pathRotation p b d h x ρ) u :=
    strict_direction_selected true _ u (path_rotation_unit p b d h x ρ) (path_rotation_direction p b d h x ρ) hu

theorem outlet_selected_time (r : TreeN) (u : C) (hu : G u) :
        SelectedTime (CNNA.MomentGap.rotor r) u :=
    strict_direction_selected false _ u (CNNA.MomentGap.rotor_unit r) (lower_rotor_direction r) hu

theorem orbit_selected_time_compact (c : Child (r248Arity o)) (k : TreeN) (u : C) (hu : G u) :
        SelectedTime (endpoint (s k)) u :=
    strict_direction_selected (direction (s k)) _ u (endpoint_unit c (s k)) (direction_strict c k) hu

theorem selected_duration_not_elapsed (p : OmegaNode o) (c : Child (r248Arity o)) (τ : TreeN → F)
        (hsel : ∀ n, P o n → oct*τ n=pi*normalizedAngle (CNNA.OrbitClockObstruction.actualRead p c n).1) :
        ¬(∀ m n, P m n → τ m≤τ n) := by
    intro hm
    have h1 := hsel (s o) (TreeN.zero_lt_succ _)
    have h2 := hsel (s (s o)) (TreeN.zero_lt_succ _)
    rw [CNNA.OrbitClockObstruction.actual_read p c] at h1 h2
    have hθ := TreeR.mul_lt_mul_of_pos_left pi_pos (CNNA.OrbitClockObstruction.principal_angle_decreases c)
    rw [← h2,← h1] at hθ
    exact TreeR.not_lt_of_le (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt oct_pos)
      (hm (s o) (s (s o)) (TreeN.lt_succ_self _))) hθ

end CNNA.OrbitDurationSelection
