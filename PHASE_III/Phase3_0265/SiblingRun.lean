import Phase3_0265.SiblingRunCore

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.SiblingCapture

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.first
local notation "hsite" => c.g.second
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "L" => mode p g c.l
local notation "Y" => ffLateralOut p hsite
local notation "R" => ffLateralOut p gR
local notation "J" => ffLateralIn p gR
local notation "G" => Radiative.step p c b
local notation "O" => Radiative.orbit p c b
local notation "Q" => LoadedContact.pulse p c
local notation "VRun" => run p c b
local notation "I" => fresh p c.toPorts
local notation "q" => cl104Beta b
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem actual_source_read (x : V p) (n : TreeN) : I (G (VRun x n)) = I (O x (s n)) := by
    have hp : LoadedContact.pilot p c (VRun x n) = LoadedContact.pilot p c (O x n) := by rw [run_pilot,Radiative.pilot_orbit]
    have hs : slot p c.toPorts (VRun x n) = slot p c.toPorts (O x n) := by rw [run_arrival,Radiative.arrival]
    rw [Radiative.orbit_succ]
    exact (Radiative.same_contact p c b (core_comparison p c b x n) hp hs).2

theorem bound_to_actual_emission (x : V p) (n j : TreeN) :
    B p (R (s j)) (P p (recordCut c) (VRun x (s n+j))) = I (O x (s n)) := by
    rw [permanent,actual_source_read]

theorem prefix_record_equal (x y : V p) (h n j : TreeN) (he : Radiative.equalPrefix p c x y h)
    (hn : TreeN.PathLT n h) :
    B p (R (s j)) (P p (recordCut c) (VRun x (s n+j))) =
        B p (R (s j)) (P p (recordCut c) (VRun y (s n+j))) := by
    rw [bound_to_actual_emission,bound_to_actual_emission,Radiative.prefix_fresh_read p c b x y h n he hn]

theorem positive_witness (d j : TreeN) :
    𝟘 < B p (R (s j)) (P p (recordCut c) (VRun (Q q 𝟙 𝟙 d) (s (s d)+j))) := by
    rw [bound_to_actual_emission]
    exact FixedRecord.matched_positive p c b d

theorem stable_threshold (x y : V p) (h n j : TreeN) (he : Radiative.equalPrefix p c x y h)
    (hn : TreeN.PathLT n h) (t : F) (ht : t < I (O x (s n))*I (O x (s n))) :
    t < E p (P p (recordCut c) (VRun y (s n+j))) := by
    have hh := regional_energy_lower p c b y n j
    rw [actual_source_read,← Radiative.prefix_fresh_read p c b x y h n he hn] at hh
    exact TreeR.lt_of_lt_of_le ht hh

end CNNA.Radiative.SiblingCapture
