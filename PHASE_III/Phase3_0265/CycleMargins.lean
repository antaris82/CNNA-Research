import Phase3_0265.TwoCycle

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.DonorReload

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "A" => L o
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "U" => run p c b
local notation "I" => fresh p c.toPorts
local notation "k" => bank p c.toPorts
local notation "i" => slot p c.toPorts
local notation "u" => LoadedContact.pilot p c
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "X" => twoInput p c b q
set_option maxHeartbeats 320000


theorem beta_interval : 𝟘 < q*q ∧ q*q < 𝟙 := by
    have hb := cl104_beta_sq b
    obtain ⟨ha,ha'⟩ := CNNA.PaperFNativeSampling.native_outlet_survival_interval b
    change 𝟘 < a*a at ha
    change a*a < 𝟙 at ha'
    constructor
    · have h := TreeR.add_lt_add_right (-(a*a)) ha'
      rw [add_neg_cancel,← hb,add_assoc,add_neg_cancel,add_zero] at h
      exact h
    · have h := TreeR.add_lt_add_right (q*q) ha
      rw [zero_add,add_comm (a*a) (q*q),hb] at h
      exact h

theorem first_fresh_positive : 𝟘 < I (G X) := by
    rw [(first_cycle p c b q).2.2.2.2.2.2]
    have hb := (beta_interval b).1
    have ha := CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b
    have h : (𝟘 : F) < a*(q*q) := TreeR.mul_pos ha hb
    have he := TreeR.add_lt_add_right a h
    rw [zero_add] at he
    rw [← mul_assoc,mul_comm q a,mul_assoc]
    exact TreeR.lt_trans ha he

theorem second_fresh_value : I (G (H X)) = -(a*(𝟙+q*q)+(q*q)*(q*q)) := by
    rw [second_fresh]
    let x := PE.var o
    let z := PE.var (s o)
    exact polyCheck_sound (lookup [a,q]) (show polyCheck
        (z*(x*(-z) + -(z*(z*z))) + x*(-PE.one))
        (-(x*(PE.one+z*z)+(z*z)*(z*z))) = true from by decide +kernel)

theorem second_fresh_negative : I (G (H X)) < 𝟘 := by
    rw [second_fresh_value]
    have ha := CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b
    have hq := (beta_interval b).1
    have hp : (𝟘 : F) < 𝟙+q*q := TreeR.lt_of_lt_of_le TreeR.zero_lt_one (by
        have he := TreeR.add_le_add_left 𝟙 (TreeR.le_of_lt hq); rwa [add_zero] at he)
    have h₁ := TreeR.mul_pos ha hp
    have h₂ := TreeR.mul_pos hq hq
    have h₃ := TreeR.add_lt_add_right ((q*q)*(q*q)) h₁
    rw [zero_add] at h₃
    have h₄ := TreeR.lt_trans h₂ h₃
    rw [TreeR.lt_def] at h₄ ⊢
    rw [neg_zero,add_zero] at h₄
    rw [neg_neg,zero_add]
    exact h₄

theorem donor_ready : 𝟘 < B p A (H X)*B p A (H X) := by
    rw [(first_cycle p c b q).1]
    exact (beta_interval b).1

theorem second_debit_positive :
    B p A (H X)*B p A (H X) +
        -(B p A (Radiative.contact p c (H X))*B p A (Radiative.contact p c (H X))) > 𝟘 := by
    rw [second_debit]
    obtain ⟨hp,hu⟩ := beta_interval b
    have h₁ := TreeR.mul_lt_mul_of_pos_left hp hu
    rw [mul_one] at h₁
    have h₂ := TreeR.mul_lt_mul_of_pos_left hp (TreeR.lt_trans h₁ hu)
    rw [mul_one] at h₂
    have h₃ : q*(q*q)*(q*(q*q)) = (q*q)*((q*q)*(q*q)) := by
        let z := PE.var o
        exact polyCheck_sound (lookup [q]) (show polyCheck
            ((z*(z*z))*(z*(z*z))) ((z*z)*((z*z)*(z*z))) = true from by decide +kernel)
    rw [h₃]
    have h₄ := TreeR.add_lt_add_right (-((q*q)*((q*q)*(q*q)))) h₂
    rw [add_neg_cancel] at h₄
    exact h₄

theorem second_read_margin (j : TreeN) :
    B p (R (s j)) (P p (SiblingCapture.recordCut c) (U X (s (s o)+j))) < 𝟘 := by
    rw [second_record]
    have h := second_fresh_negative p c b
    rwa [second_fresh] at h

theorem first_read_margin (j : TreeN) :
    𝟘 < B p (R (s j)) (P p (SiblingCapture.recordCut c) (U X (s o+j))) := by
    rw [first_record]
    have h := first_fresh_positive p c b
    rwa [(first_cycle p c b q).2.2.2.2.2.2] at h

theorem matched_triggers : u X*i X = 𝟙 ∧ u (H X)*i (H X) = -𝟙 :=
    ⟨first_match p c b q,second_match p c b q⟩

theorem equal_trigger_cost : i X*i X = 𝟙 ∧ i (H X)*i (H X) = 𝟙 ∧ u X = u (H X) := by
    obtain ⟨_,_,hu,hi,_,_,_,_⟩ := prepared_reads p c q q 𝟙 𝟙 (-𝟙)
    obtain ⟨_,_,hu',hi',_,_,_⟩ := first_cycle p c b q
    change u X = 𝟙 at hu
    change i X = 𝟙 at hi
    rw [hi,hi',hu,hu',one_mul,neg_mul_neg,one_mul]
    exact ⟨rfl,rfl,rfl⟩

end CNNA.Radiative.DonorReload
