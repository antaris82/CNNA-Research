import PhysicalOutletLatch
import PhaseOrbitOrientation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleNames CNNA.D2AngleLimit
open CNNA.D2RadianSymmetry CNNA.D2RadianNorm CNNA.PaperEWaiting.RealAngle
open CNNA.D2PhaseOrbitOrientation CNNA.MatchedOutletStop CNNA.PhysicalOutletLatch
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.SeriesD2Scale CNNA.SeriesD2ArcCost CNNA.D2TimeOpt
namespace CNNA.OrbitMatchedStop
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "U" => r173RotationOne
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "T" => CNNA.EarlyInlet.scaledTime

theorem orbit_positive_angle (c : Child (r248Arity o)) (k : TreeN) :
    (value (endpointName (s k))).1<𝟙 := by
  rw [endpoint_val]
  let z := endpoint (s k)
  have h : z.1*z.1+z.2*z.2=𝟙 := endpoint_unit c (s k)
  have hi : 𝟘<z.2*z.2 := CNNA.PaperELag.positive_sine k
  have hh := TreeR.add_lt_add_right (z.1*z.1) hi
  rw [zero_add,add_comm (z.2*z.2),h] at hh
  exact CNNA.PaperELag.inside hh

def orbitStop (c : Child (r248Arity o)) (k : TreeN) : TreeN → TreeN :=
  matchedStop (direction (s k)) (endpointName (s k)) (name_unit c (s k)) (name_compatible (s k))

theorem orbit_stop_optimal (c : Child (r248Arity o)) (k : TreeN) (u : C) (hu : G u) :
    let θ := pi*normalizedAngle (endpoint (s k)).1
    let n := orbitStop c k
    ∃ τ h : F, 𝟘<τ ∧ h*τ=𝟙 ∧ oct*τ=θ ∧ price τ h θ=θ ∧
      ConvergesTo (fun b => T b (n b)) τ ∧
      (∀ τ' h' : F, 𝟘<τ' → h'*τ'=𝟙 → θ≤price τ' h' θ ∧ (price τ' h' θ=θ ↔ τ'=τ)) ∧
      ∃ w : TreeN → C, (∀ b, G (w b) ∧ ref (w b) (n b)=endpoint (s k) ∧
        ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v (n b)=endpoint (s k) →
          chordSum U (fun _ => w b) (n b) ≤ chordSum U v (n b)) ∧
      ConvergesTo (fun b => relativeCost u (w b) (n b) b) θ ∧
      ∀ (p : OmegaNode o) (c₀ : CNNA.SixArm.Site) (x : C),
        ConvergesTo (fun b => cost p c₀ b u x (turns u (fun _ => w b)) (n b)) (θ*D x) := by
  rw [← endpoint_val (s k)]
  exact matched_stop_optimal (direction (s k)) (endpointName (s k)) (name_unit c (s k))
    (name_compatible (s k)) (orbit_positive_angle c k) u hu

theorem source_orbit_matches (p : OmegaNode o) (c : Child (r248Arity o)) (k : TreeN) :
    ffFoilAdjacentRead p o c (omegaHaarCompletion_responseIterate p (r249Base p o)
      (r249Deep p o (s o) [c]) (s k) (ffFoilAdjacentChart p o c 𝟙 𝟘)) =
      value (endpointName (s k)) := by
  rw [endpoint_val]
  exact endpoint_actual p c (s k)

theorem orbit_stop_actual_first (c : Child (r248Arity o)) (k : TreeN)
    (p : OmegaNode o) (site : CNNA.SixArm.Site) (b : TreeN) (u v : C) (hu : G u) (hv : G v) :
    let targetName := survivalTargetName (direction (s k)) (endpointName (s k)) (name_unit c (s k)) (name_compatible (s k))
    residualRead p site b u v (orbitStop c k b)≤ofQ (CNNA.OutletFirstHit.target targetName b) ∧
    ∀ j, TreeN.PathLT j (orbitStop c k b) →
      ofQ (CNNA.OutletFirstHit.target targetName b)<residualRead p site b u v j :=
  matched_stop_actual_first (direction (s k)) (endpointName (s k)) (name_unit c (s k)) (name_compatible (s k))
    p site b u v hu hv

theorem orbit_controller_active (c : Child (r248Arity o)) (k : TreeN)
    (p : OmegaNode o) (site : CNNA.SixArm.Site) (b : TreeN) (u : C)
    (v : OmegaHaarNamedEnergyCompletion p) (j : TreeN) :
    let targetName := survivalTargetName (direction (s k)) (endpointName (s k)) (name_unit c (s k)) (name_compatible (s k))
    CNNA.OutletFirstHit.target targetName b <
      (matchedControlledRun (direction (s k)) (endpointName (s k)) (name_unit c (s k)) (name_compatible (s k))
        p site b u v j).1 ↔ TreeN.PathLT j (orbitStop c k b) :=
  matched_controlled_active _ _ _ _ p site b u v j

end CNNA.OrbitMatchedStop
