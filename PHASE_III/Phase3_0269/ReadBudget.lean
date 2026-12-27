import Phase3_0269.FixedOmega

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.JointStep CNNA.SixArmBudget

namespace CNNA.ReadBudget

local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "D" => r173RotationNorm
local notation "B" => omegaHaarCompletion_pair

theorem joint_budget (p : N) (c : SixArm.Site) (x : V p) (n : TreeN) :
        D (SixArm.bank p c x) + inputPrefix (SixArm.inlet p c x) n ≤ B p x x := by
    have h := TreeR.add_le_add_right
        (D (SixArm.bank p c x) + inputPrefix (SixArm.inlet p c x) n)
        (r73_sqDist_nonneg p x (preparePrefix p c (SixArm.bank p c x) (SixArm.inlet p c x) n))
    rw [zero_add,StreamSynthesis.projection_balance p c (SixArm.bank p c x)
        (SixArm.inlet p c x) x rfl rfl n] at h
    exact h

end CNNA.ReadBudget
