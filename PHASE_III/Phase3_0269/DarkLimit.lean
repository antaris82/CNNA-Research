import Phase3_0269.DarkCost
import Phase3_0269.SixArmDecision

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.DarkCost

namespace CNNA.DarkLimit

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "A" => cl104A
local notation "T" => cl104Beta
local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion

theorem cost_nonneg (b : TreeN) (z : C) : 𝟘 ≤ cost b z :=
    c109_add_nonneg (c109_mul_self_nonneg _) (c109_mul_self_nonneg _)

theorem cost_bound (b : TreeN) (z : C) :
        cost b z ≤ (D z+D z)+(D z+D z) := by
    let w : C := (pos z,negAxis z)
    let v := M (rotor b) w
    have hw : D w = D z+D z := axis_energy z
    have hv : D v = D z+D z := by
        unfold v
        rw [r173Rotation_norm_mul,rotor_unit,one_mul,hw]
    have h₁ : v.1*v.1 ≤ D z+D z := by
        have h := TreeR.add_le_add_left (v.1*v.1) (c109_mul_self_nonneg v.2)
        rw [add_zero] at h
        rw [← hv]
        exact h
    have h₂ : w.2*w.2 ≤ D z+D z := by
        have h := TreeR.add_le_add_right (w.2*w.2) (c109_mul_self_nonneg w.1)
        rw [zero_add] at h
        rw [← hw]
        exact h
    have h₃ : A b*A b ≤ (𝟙 : F) := by
        have h := TreeR.add_le_add_left (A b*A b) (c109_mul_self_nonneg (T b))
        rw [add_zero,DarkCost.unit] at h
        exact h
    have h₄ := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg v.1) h₃
    rw [mul_one,mul_comm (v.1*v.1),mul_mul_mul_comm] at h₄
    exact TreeR.add_le_add (TreeR.le_trans h₄ h₁) h₂

theorem varying_cost_drain (b : TreeN → TreeN) (z : TreeN → C)
        (h : ConvergesTo (fun n => D (z n)) 𝟘) :
        ConvergesTo (fun n => cost (b n) (z n)) 𝟘 := by
    have h₂ := TreeR.converges_add h h
    have h₄ := TreeR.converges_add h₂ h₂
    rw [zero_add,zero_add] at h₄
    intro k
    obtain ⟨m,hm⟩ := h₄ k
    refine ⟨m,fun n hn => ?_⟩
    have hp := ofQ_le_ofQ (eps_nonneg (K:=QStar) k)
    rw [ofQ_zero] at hp
    exact ⟨TreeR.le_trans (cost_bound (b n) (z n)) (hm n hn).1,
        c109_add_nonneg (cost_nonneg _ _) hp⟩

theorem cost_drain (b : TreeN) (z : TreeN → C)
        (h : ConvergesTo (fun n => D (z n)) 𝟘) :
        ConvergesTo (fun n => cost b (z n)) 𝟘 :=
    varying_cost_drain (fun _ => b) z h

theorem omega_cost_drain (p : N) (c : SixArm.Site) (b : TreeN)
        (u : C) (hu : r173RotationUnit u) (x : V p) :
        ConvergesTo (fun n => cost b (SixArm.bank p c (SixArm.path p c b u x n))) 𝟘 :=
    cost_drain b _ (omega_active_drain p c b u hu x)

end CNNA.DarkLimit
