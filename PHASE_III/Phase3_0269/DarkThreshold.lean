import Phase3_0269.DarkTerminal
import Phase3_0269.DarkFeedback

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.DarkCost CNNA.DarkPath
namespace CNNA.DarkThreshold

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "R" => nativeOutletSurvival
local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion

theorem feasible_iff (p : N) (c : SixArm.Site) (b : TreeN) (x : C) (B : F) :
        (∃ y : V p, ∃ I : F, let w := SixArm.read p c y
            w.x = x ∧ silent b w ∧ ConvergesTo (inputPrefix w.inlet) I ∧ I ≤ B)
        ↔ cost b x ≤ R b*(B+B) := by
    constructor
    · rintro ⟨y,I,hx,hs,hi,hb⟩
      obtain ⟨J,hj,hl,_⟩ := DarkTerminal.omega_minimum p c b y hs
      have he := TreeR.limit_unique hj hi
      rw [he,hx] at hl
      have hh := TreeR.le_trans (TreeR.add_le_add_right I hb) (TreeR.add_le_add_left B hb)
      exact TreeR.le_trans hl (TreeR.mul_le_mul_of_nonneg_left
          (TreeR.le_of_lt (native_outlet_survival_interval b).1) hh)
    · intro h
      obtain ⟨y,I,hx,_,hs,_,hi,he,_⟩ := DarkFeedback.omega_attained p c b x
      refine ⟨y,I,hx,hs,hi,TreeR.le_of_not_lt ?_⟩
      intro ht
      have h1 := TreeR.add_lt_add_right B ht
      have h2 := TreeR.add_lt_add_right I ht
      rw [add_comm I B] at h1
      have h3 := TreeR.mul_lt_mul_of_pos_left (native_outlet_survival_interval b).1
          (TreeR.lt_trans h1 h2)
      rw [he] at h3
      exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le h3 h)

end CNNA.DarkThreshold
