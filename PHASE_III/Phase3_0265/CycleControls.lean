import Phase3_0265.ReloadPrefix
import Phase3_0265.PreparationBudget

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
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "U" => run p c b
local notation "I" => fresh p c.toPorts
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "q" => cl104Beta b
local notation "a" => cl104A b
local notation "X" => twoInput p c b q
local notation "X0" => twoInput p c b 𝟘
set_option maxHeartbeats 320000


theorem first_debit_positive :
    𝟘 < B p A X*B p A X + -(B p A (Radiative.contact p c X)*B p A (Radiative.contact p c X)) := by
    obtain ⟨hl,_,_,_,hb,_,_,_⟩ := prepared_reads p c q q 𝟙 𝟙 (-𝟙)
    have h := (contact_plus p c X (first_match p c b q)).1
    change B p A X = q at hl
    change bank p c.toPorts X = 𝟘 at hb
    rw [hl,h,hb,neg_zero,zero_mul,neg_zero,add_zero]
    exact (beta_interval b).1

theorem zero_donor_debit_negative :
    B p A (H X0)*B p A (H X0) + -(B p A (Radiative.contact p c (H X0))*B p A (Radiative.contact p c (H X0))) < 𝟘 := by
    rw [second_debit,zero_mul,zero_add]
    have hq := (beta_interval b).1
    have hp := TreeR.mul_pos hq (TreeR.mul_pos hq hq)
    have he : q*(q*q)*(q*(q*q)) = (q*q)*((q*q)*(q*q)) := by
        let z := PE.var o
        exact polyCheck_sound (lookup [q]) (show polyCheck ((z*(z*z))*(z*(z*z))) ((z*z)*((z*z)*(z*z))) = true from by decide +kernel)
    rw [he,TreeR.lt_def,neg_neg,zero_add]
    rw [TreeR.lt_def,neg_zero,add_zero] at hp
    exact hp

theorem zero_donor_still_emits : I (G (H X0)) < 𝟘 := by
    rw [second_fresh,neg_zero,mul_zero,zero_add]
    have he : q*(-(q*(q*q))) + a*(-𝟙) = -((q*q)*(q*q)+a) := by
        let z := PE.var o
        let x := PE.var (s o)
        exact polyCheck_sound (lookup [q,a]) (show polyCheck
            (z*(-(z*(z*z))) + x*(-PE.one)) (-((z*z)*(z*z)+x)) = true from by decide +kernel)
    rw [he,TreeR.lt_def,neg_neg,zero_add]
    have hq := (beta_interval b).1
    have ha := CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b
    have hh := TreeR.add_lt_add_right a (TreeR.mul_pos hq hq)
    rw [zero_add] at hh
    have hpos := TreeR.lt_trans ha hh
    rw [TreeR.lt_def,neg_zero,add_zero] at hpos
    exact hpos

def threshold : F := c109Half * (I (G X)*I (G X))

theorem threshold_positive : 𝟘 < threshold p c b :=
    TreeR.mul_pos c109_half_pos (TreeR.mul_pos (first_fresh_positive p c b) (first_fresh_positive p c b))

theorem threshold_first : threshold p c b < I (G X)*I (G X) := by
    have h := TreeR.add_lt_add_right (threshold p c b) (threshold_positive p c b)
    rw [zero_add] at h
    have hh : threshold p c b+threshold p c b = I (G X)*I (G X) := by
        unfold threshold
        rw [← right_distrib,c109_half_double,one_mul]
    rwa [hh] at h

theorem second_square_larger : I (G X)*I (G X) < I (G (H X))*I (G (H X)) := by
    let f := I (G X)
    have hf : 𝟘 < f := first_fresh_positive p c b
    have hq := (beta_interval b).1
    have hq₄ := TreeR.mul_pos hq hq
    have h₂ : f < f+(q*q)*(q*q) := by
        have hh := TreeR.add_lt_add_right f hq₄
        rw [zero_add,add_comm ((q*q)*(q*q)) f] at hh
        exact hh
    have hs := TreeR.mul_lt_mul_of_pos_left hf h₂
    have ht := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans hf h₂) h₂
    rw [mul_comm (f+(q*q)*(q*q)) f] at ht
    have hval : f = a*(𝟙+q*q) := by
        unfold f
        rw [(first_cycle p c b q).2.2.2.2.2.2,← mul_assoc,mul_comm q a,mul_assoc,left_distrib,mul_one,add_comm]
    rw [second_fresh_value,neg_mul_neg]
    rw [← hval]
    exact TreeR.lt_trans hs ht

theorem common_threshold_first (j : TreeN) : threshold p c b < E p (P p (SiblingCapture.recordCut c) (U X (s o+j))) := by
    have h := regional_energy_lower p c b X o j
    rw [run_zero] at h
    exact TreeR.lt_of_lt_of_le (threshold_first p c b) h

theorem common_threshold_second (j : TreeN) : threshold p c b < E p (P p (SiblingCapture.recordCut c) (U X (s (s o)+j))) := by
    have h := regional_energy_lower p c b X (s o) j
    rw [run_one] at h
    exact TreeR.lt_of_lt_of_le (TreeR.lt_trans (threshold_first p c b) (second_square_larger p c b)) h

theorem late_first_signed (z : V p) (h : samePrefix p c X z (s (s o))) (j : TreeN) :
    B p (R (s (s j))) (P p (SiblingCapture.recordCut c) (U z (s (s o)+j))) = I (G X) := by
    have e := prefix_record p c b X z (s (s o)) o (s j) h (TreeN.zero_lt_succ _)
    rw [TreeN.add_succ,← TreeN.succ_add] at e
    rw [← e]
    have hh := permanent p c b X o (s j)
    rw [TreeN.add_succ,← TreeN.succ_add,run_zero] at hh
    exact hh

theorem late_second_signed (z : V p) (h : samePrefix p c X z (s (s o))) (j : TreeN) :
    B p (R (s j)) (P p (SiblingCapture.recordCut c) (U z (s (s o)+j))) = I (G (H X)) := by
    rw [← prefix_record p c b X z (s (s o)) (s o) j h (TreeN.lt_succ_self _),permanent,run_one]

end CNNA.Radiative.DonorReload
