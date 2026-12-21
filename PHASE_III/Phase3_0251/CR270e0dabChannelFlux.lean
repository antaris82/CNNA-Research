import Phase3_0251.CR270e0dabMaxwellChannel

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.ClosedReturn
namespace CNNA.MaxwellChannel

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "Y" => ffLateralOut p h
local notation "W" => ffLateralIn p h
local notation "T" => round p c b

local notation "R" => outgoing p c
local notation "I" => incoming p c
local notation "E" => electric p c
local notation "M" => magnetic p c

def density (z : V p) (j : TreeN) := R z j * R z j + I z j * I z j
def flux (z : V p) (j : TreeN) := R z j * R z j + -(I z (s j) * I z (s j))
def contact (z : V p) := activeEnergy p c z + slot p c z * slot p c z

local notation "D" => density p c
local notation "J" => flux p c
local notation "C" => contact p c

theorem field_energy (z : V p) (j : TreeN) :
    E z j * E z j + M z j * M z j = D z j + D z j ∧
    E z j * M z j = R z j * R z j + -(I z j * I z j) := by
    let x := PE.var o
    let y := PE.var (s o)
    exact ⟨polyCheck_sound (lookup [R z j,I z j])
        (show polyCheck ((x+y)*(x+y)+(x+ -y)*(x+ -y)) ((x*x+y*y)+(x*x+y*y)) = true from by decide +kernel),
        polyCheck_sound (lookup [R z j,I z j])
        (show polyCheck ((x+y)*(x+ -y)) (x*x+ -(y*y)) = true from by decide +kernel)⟩

theorem continuity (z : V p) (j : TreeN) :
    D (T z) (s j) + J z (s j) = D z (s j) + J z j := by
    unfold density flux
    rw [shift_in,shift_out,add_add_add_comm,add_neg_cancel,add_zero,
        add_add_add_comm (R z (s j)*R z (s j)),add_neg_cancel,add_zero,add_comm]

theorem open_port (z : V p) :
    activeEnergy p c (T z) + R (T z) o * R (T z) o = C z := by
    obtain ⟨hr,hf,hu⟩ := round_reads p c b z
    change activeEnergy p c (T z) + ClosedReturn.fresh p c (T z) * ClosedReturn.fresh p c (T z) = _
    unfold contact activeEnergy
    rw [hu,hr,hf,add_right_comm,phase_energy,add_right_comm]
    unfold drive
    rw [phase_energy]

theorem boundary (z : V p) : C (T z) + D (T z) o + J z o = C z + D z o := by
    have port := open_port p c b z
    have hslot : slot p c (T z) = I z o := right_slot p c b z
    unfold contact density flux
    unfold contact at port
    rw [hslot,shift_in,add_add_add_comm (activeEnergy p c (T z)),port,add_assoc (activeEnergy p c z + slot p c z * slot p c z),
        add_add_add_comm (I z o*I z o),add_neg_cancel,add_zero,add_comm (I z o*I z o)]

def window (z : V p) : TreeN → F
    | [] => C z + D z o
    | _ :: j => window z j + D z (s j)

theorem finite_balance (z : V p) (j : TreeN) :
    window p c (T z) j + J z j = window p c z j := by
    induction j with
    | nil => exact boundary p c b z
    | cons hd j ih =>
        cases hd
        change window p c (T z) j + D (T z) (s j) + J z (s j) = window p c z j + D z (s j)
        rw [add_assoc,continuity,add_comm (D z (s j)),← add_assoc,ih]

theorem clean_flux (z : V p) (hz : ClosedReturn.clean p c z) (j : TreeN) :
    J z j = E z j * M z j ∧ J z j = D z j := by
    have h0 : I z j = 𝟘 := hz.2 j
    have h1 : I z (s j) = 𝟘 := hz.2 (s j)
    rw [(field_energy p c z j).2]
    unfold density flux
    rw [h0,h1,mul_zero,neg_zero]
    exact ⟨rfl,rfl⟩

end CNNA.MaxwellChannel
