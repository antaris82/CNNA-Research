import Phase3_0269.DarkPath
import Phase3_0269.DarkLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.DarkCost CNNA.DarkPath CNNA.SixArmDecision
namespace CNNA.DarkTerminal

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion

theorem lower_with_loss (b : TreeN) (w : State) (hd : silent b w) (I : F)
        (hi : ConvergesTo (inputPrefix w.inlet) I)
        (hc : ConvergesTo (fun n => cost b (bank b w n)) 𝟘) (n : TreeN) :
        cost b w.x + loss b w n ≤ R b*(I+I) := by
    have h := TreeR.converges_add
        (TreeR.converges_mul (omegaRealConverges_constant (R b)) (TreeR.converges_add hi hi)) hc
    rw [add_zero] at h
    have ht : ConvergesTo (fun j => cost b w.x+loss b w j) (R b*(I+I)) := by
        rw [← funext (path_identity b w hd)]
        exact h
    have hl := TreeR.lub_of_monotone_converges (f:=fun j => cost b w.x+loss b w j)
        (fun _ _ hp => TreeR.add_le_add_left _ (loss_mono b w hp)) ht
    exact hl.1 _ ⟨n,rfl⟩

theorem exact_iff (b : TreeN) (w : State) (hd : silent b w) (I : F)
        (hi : ConvergesTo (inputPrefix w.inlet) I)
        (hc : ConvergesTo (fun n => cost b (bank b w n)) 𝟘) :
        cost b w.x = R b*(I+I) ↔ ∀ n, bias b (bank b w n) (w.inlet n) = 𝟘 := by
    constructor
    · intro he n
      have hh := lower_with_loss b w hd I hi hc (s n)
      rw [← he] at hh
      have hz := TreeR.add_le_add_left (-(cost b w.x)) hh
      rw [← add_assoc,neg_add_cancel,zero_add] at hz
      have hs := TreeR.add_le_add_left (sq (bias b (bank b w n) (w.inlet n))) (loss_nonneg b w n)
      rw [add_zero] at hs
      have hq := TreeR.le_antisymm (TreeR.le_trans hs hz) (c109_mul_self_nonneg _)
      exact (omegaReal_square_eq_zero_iff _).mp hq
    · intro hp
      have h := TreeR.converges_add
          (TreeR.converges_mul (omegaRealConverges_constant (R b)) (TreeR.converges_add hi hi)) hc
      rw [add_zero] at h
      have he : (fun j => R b*(inputPrefix w.inlet j+inputPrefix w.inlet j)+cost b (bank b w j)) =
                (fun _ : TreeN => cost b w.x) := by
          funext j
          rw [path_identity b w hd j,no_loss b w hp j,add_zero]
      rw [he] at h
      exact TreeR.limit_unique (omegaRealConverges_constant _) h

set_option maxHeartbeats 1500000 in
theorem omega_minimum (p : N) (c : SixArm.Site) (b : TreeN) (x : V p)
        (hd : silent b (SixArm.read p c x)) :
        ∃ I, let w := SixArm.read p c x
             ConvergesTo (inputPrefix w.inlet) I ∧
             cost b w.x ≤ R b*(I+I) ∧
             (cost b w.x = R b*(I+I) ↔ ∀ n, bias b (bank b w n) (w.inlet n) = 𝟘) := by
    obtain ⟨I,hi,_⟩ := inlet_total_exists p c x
    let w := SixArm.read p c x
    have hc : ConvergesTo (fun n => cost b (bank b w n)) 𝟘 := by
        have h : (fun n => bank b w n) =
            (fun n => SixArm.bank p c (SixArm.path p c b (rotor b) x n)) := by
            funext n
            unfold bank w
            rw [← SixArm.read_path p c b (rotor b) (rotor_unit b) x n]
            rfl
        have he : (fun n => cost b (bank b w n)) = (fun n => cost b (SixArm.bank p c (SixArm.path p c b (rotor b) x n))) := by
            funext n
            exact congrArg (cost b) (congrFun h n)
        rw [he]
        exact DarkLimit.omega_cost_drain p c b (rotor b) (rotor_unit b) x
    have hz := lower_with_loss b w hd I hi hc o
    change cost b w.x + 𝟘 ≤ _ at hz
    rw [add_zero] at hz
    exact ⟨I,hi,hz,exact_iff b w hd I hi hc⟩

end CNNA.DarkTerminal
