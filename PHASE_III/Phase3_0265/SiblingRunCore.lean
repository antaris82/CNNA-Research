import Phase3_0265.SiblingTransport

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
set_option maxHeartbeats 100000
set_option maxRecDepth 4096

theorem core_trans (x y z : V p) (hxy : Radiative.equalCore p c x y) (hyz : Radiative.equalCore p c y z) : Radiative.equalCore p c x z :=
    ⟨hxy.1.trans hyz.1,hxy.2.1.trans hyz.2.1,hxy.2.2.trans hyz.2.2⟩

theorem core_step (x : V p) (n : TreeN) (ih : Radiative.equalCore p c (VRun x n) (O x n)) :
    Radiative.equalCore p c (VRun x (s n)) (O x (s n)) := by
    have hp : LoadedContact.pilot p c (VRun x n) = LoadedContact.pilot p c (O x n) :=
        (run_pilot p c b x n).trans (Radiative.pilot_orbit p c b x n).symm
    have hs : slot p c.toPorts (VRun x n) = slot p c.toPorts (O x n) :=
        (run_arrival p c b x n).trans (Radiative.arrival p c b x n).symm
    have hh := (Radiative.same_contact p c b ih hp hs).1
    exact core_trans p c (next p c b (VRun x n)) (G (VRun x n)) (G (O x n)) (next_source_core p c b (VRun x n)) hh

theorem core_zero (x : V p) : Radiative.equalCore p c (VRun x o) (O x o) := by
    change Radiative.equalCore p c x x
    exact ⟨rfl,rfl,rfl⟩

theorem core_comparison (x : V p) (n : TreeN) : Radiative.equalCore p c (VRun x n) (O x n) :=
    @TreeN.«induction» (fun k => Radiative.equalCore p c (VRun x k) (O x k))
        (core_zero p c b x) (core_step p c b x) n

end CNNA.Radiative.SiblingCapture
