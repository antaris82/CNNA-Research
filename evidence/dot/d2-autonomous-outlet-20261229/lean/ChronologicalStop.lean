import ActualAdjacentClock
import OrbitMatchedStop

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.D2AngleNames CNNA.D2PhaseOrbitOrientation CNNA.OrbitMatchedStop
open CNNA.D2TimeOpt CNNA.SeriesD2Scale CNNA.MatchedOutletStop CNNA.PhysicalOutletLatch

namespace CNNA.ChronologicalStop
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "T" => CNNA.EarlyInlet.scaledTime
local notation "tick" => CNNA.ActualAdjacentClock.tick

theorem successive_read_name (p : OmegaNode o) (c : Child (r248Arity o)) (z : C) (hz : G z) (n : TreeN) :
    value (endpointName (s o)) = CNNA.ActualAdjacentClock.increment p o c z n := by
  have h := source_orbit_matches p c o
  change CNNA.OrbitClockObstruction.actualRead p c (s o) = value (endpointName (s o)) at h
  rw [← CNNA.ActualAdjacentClock.binary_read, CNNA.ActualAdjacentClock.read_formula,
      r240_power_succ,r173Rotation_mul_one] at h
  change r173RotationMul (ffFoilAdjacentCoord o) r173RotationOne = value (endpointName (s o)) at h
  rw [r173Rotation_mul_one] at h
  rw [CNNA.ActualAdjacentClock.increment_constant p o c z hz]
  exact h.symm

theorem successive_tick_duration (p : OmegaNode o) (c : Child (r248Arity o))
    (z : C) (hz : G z) (n : TreeN) (u : C) (hu : G u) :
    let θ := tick (CNNA.ActualAdjacentClock.increment p o c z n)
    ∃ τ h : F, 𝟘<τ ∧ h*τ=𝟙 ∧ oct*τ=θ ∧ price τ h θ=θ ∧
      ConvergesTo (fun b => T b (orbitStop c o b)) τ := by
  dsimp only
  rw [← successive_read_name p c z hz n,endpoint_val]
  obtain ⟨τ,h,hτ,hinv,he,hp,ht,_⟩ := orbit_stop_optimal c o u hu
  exact ⟨τ,h,hτ,hinv,he,hp,ht⟩

end CNNA.ChronologicalStop
