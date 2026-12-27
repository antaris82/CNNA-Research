import Phase3_0269.PulseComparison

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.ExteriorChoice CNNA.SixArmBudget CNNA.PulseComparison

namespace CNNA.HistoryCarrier

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "t₃" => s (s (s o))

variable (p : N) (c : SixArm.Site) (b : TreeN)

theorem terminal_inlet (d : Bool) (k : TreeN) :
        SixArm.inlet p c (SixArm.path p c b (rotor b)
            (SixArm.prepared_exterior p c b d) (t₃+k)) = blank := by
    change (SixArm.read p c (SixArm.path p c b (rotor b)
            (SixArm.prepared_exterior p c b d) (t₃+k))).inlet = blank
    rw [SixArm.read_path p c b _ (rotor_unit b),SixArm.reads_exterior]
    exact (beyond_three b d k).2.1

theorem initial_finite (d : Bool) :
        ∀ j, (SixArm.inlet p c (SixArm.prepared_exterior p c b d))
            (t₃+j) = czero := by
    intro j
    change (SixArm.read p c (SixArm.prepared_exterior p c b d)).inlet (t₃+j) = czero
    rw [SixArm.reads_exterior]
    have h := finite_input b d
    rw [h,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.zero_add]
    rfl

end CNNA.HistoryCarrier
