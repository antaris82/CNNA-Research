import FundedSpectator

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.FundedStatistics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "debit" => CNNA.RadiativeStability.debit

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "U" => L (s (s (s (s o))))
local notation "Y" => ffLateralOut p c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "G" => CNNA.Radiative.step p c b
local notation "C" => CNNA.Radiative.contact p c
local notation "H" => next p c b
local notation "O" => run p c b
local notation "q" => cl104Beta b
local notation "a" => cl104A b
local notation "X" => twoInput p c b q
local notation "X0" => twoInput p c b 𝟘
local notation "F₀" => fresh p c.toPorts

def on : V p := X
def off : V p := shifted p c q X0

theorem prepared_spectator_dark (r d v t w : F) : B p U (prepared p c r d v t w) = 𝟘 := by
    have h (j : TreeN) (h : j ≠ s (s (s (s o)))) : B p U (L j) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (spectator_left p c j h)
    rw [prepared_read]
    unfold Radiative.arrived LoadedContact.loaded
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        h o (by decide +kernel),h (s (s o)) (by decide +kernel),h (s (s (s o))) (by decide +kernel),
        (omegaHaarCompletion_pair_comm p U (Y o)).trans (spectator_y p c o),
        (omegaHaarCompletion_pair_comm p U (W o)).trans (spectator_w p c o),mul_zero,add_zero]

theorem shift_energy (x : V p) (r : F) (hx : B p U x = 𝟘) :
    E p (shifted p c r x) = E p x+r*r := by
    have hx' : B p x U = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans hx
    rw [← omegaHaarCompletion_pair_self,shifted,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,hx,hx',omegaHaarCompletion_pair_scale_left,LoadedContact.same,mul_zero,add_zero,zero_add,mul_one,
        omegaHaarCompletion_pair_self]

theorem equal_energy : E p (on p c b) = E p (off p c b) := by
    unfold on off twoInput
    rw [shift_energy p c _ _ (prepared_spectator_dark p c _ _ _ _ _),prepared_energy,prepared_energy,
        zero_mul,add_zero,neg_mul_neg]
    simp only [add_comm,add_left_comm]

theorem square_inlet_eq (n : TreeN) :
    LoadedContact.feed p c (on p c b) n = LoadedContact.feed p c (off p c b) n := by
    unfold on off
    rw [same_feed]
    obtain ⟨_,_,_,hi,_,_,hw,ht⟩ := prepared_reads p c q q 𝟙 𝟙 (-𝟙)
    obtain ⟨_,_,_,hi0,_,_,hw0,ht0⟩ := prepared_reads p c q 𝟘 𝟙 𝟙 (-𝟙)
    unfold twoInput
    cases n with
    | nil => exact hi.trans hi0.symm
    | cons j n =>
        cases j
        cases n with
        | nil => exact hw.trans hw0.symm
        | cons j n =>
            cases j
            exact (ht n).trans (ht0 n).symm

theorem equal_pilot : LoadedContact.pilot p c (on p c b) = LoadedContact.pilot p c (off p c b) := by
    unfold on off LoadedContact.pilot
    rw [probe_unchanged p c q X0 _ (spectator_left p c _ (by decide +kernel))]
    exact (prepared_reads p c q q 𝟙 𝟙 (-𝟙)).2.2.1.trans (prepared_reads p c q 𝟘 𝟙 𝟙 (-𝟙)).2.2.1.symm

theorem debit_shift (r : F) (x : V p) : debit p c (shifted p c r x) = debit p c x := by
    unfold CNNA.RadiativeStability.debit
    rw [contact_shift,
        probe_unchanged p c r x _ (spectator_left p c _ (by decide +kernel)),
        probe_unchanged p c r (C x) _ (spectator_left p c _ (by decide +kernel))]

theorem fresh_shift (r : F) (x : V p) : F₀ (G (shifted p c r x)) = F₀ (G x) := by
    rw [step_shift]
    exact probe_unchanged p c r (G x) _ (spectator_y p c _)

theorem debit_first (d : F) :
    debit p c (twoInput p c b d) = q*q := by
    obtain ⟨hl,_,_,_,hb,_,_,_⟩ := prepared_reads p c q d 𝟙 𝟙 (-𝟙)
    have h := (contact_plus p c (twoInput p c b d) (first_match p c b d)).1
    unfold CNNA.RadiativeStability.debit
    change B p (L o) (twoInput p c b d) = q at hl
    change bank p c.toPorts (twoInput p c b d) = 𝟘 at hb
    rw [hl,h,hb,neg_zero,zero_mul,neg_zero,add_zero]

theorem both_first_funded :
    𝟘 < debit p c (on p c b) ∧ 𝟘 < debit p c (off p c b) := by
    unfold on off
    rw [debit_shift,debit_first,debit_first]
    exact ⟨(beta_interval b).1,(beta_interval b).1⟩

theorem second_funding_differs :
    𝟘 < debit p c (H (on p c b)) ∧ debit p c (H (off p c b)) < 𝟘 := by
    unfold on off
    rw [next_shift,debit_shift]
    exact ⟨second_debit_positive p c b,zero_donor_debit_negative p c b⟩

theorem off_second_value : F₀ (G (H (off p c b))) = -(a+(q*q)*(q*q)) := by
    unfold off
    rw [next_shift,fresh_shift,second_fresh,neg_zero,mul_zero,zero_add]
    let AA := PE.var o
    let Q := PE.var (s o)
    exact polyCheck_sound (lookup [a,q]) (show polyCheck
        (Q*(-(Q*(Q*Q)))+AA*(-PE.one)) (-(AA+(Q*Q)*(Q*Q)))=true from by decide +kernel)

def commonThreshold : F := c109Half*(a*a)

theorem threshold_pos : 𝟘 < commonThreshold b := by
    have ha := CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b
    exact TreeR.mul_pos c109_half_pos (TreeR.mul_pos ha ha)

theorem alpha_margin : commonThreshold b < a*a := by
    have h := TreeR.add_lt_add_right (commonThreshold b) (threshold_pos b)
    rw [zero_add] at h
    have he : commonThreshold b + commonThreshold b = a*a := by
        unfold commonThreshold
        rw [← right_distrib,c109_half_double,one_mul]
    rwa [he] at h

theorem second_write_both :
    commonThreshold b < F₀ (G (H (on p c b)))*F₀ (G (H (on p c b))) ∧
    commonThreshold b < F₀ (G (H (off p c b)))*F₀ (G (H (off p c b))) := by
    have ha := CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b
    have hq := (beta_interval b).1
    have hq4 := TreeR.mul_pos hq hq
    have hl : a ≤ a+(q*q)*(q*q) := by
        have h := TreeR.add_le_add_left a (TreeR.le_of_lt hq4)
        rwa [add_zero] at h
    have hA : a ≤ a*(𝟙+q*q)+(q*q)*(q*q) := by
        have h := TreeR.add_le_add_right ((q*q)*(q*q)) (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ha)
            (by have hh := TreeR.add_le_add_left (𝟙:F) (TreeR.le_of_lt hq); rwa [add_zero] at hh))
        rw [mul_one] at h
        exact TreeR.le_trans hl h
    constructor
    · unfold on
      rw [second_fresh_value,neg_mul_neg]
      exact TreeR.lt_of_lt_of_le (alpha_margin b) (c109_sq_le_sq (TreeR.le_of_lt ha) hA)
    · rw [off_second_value,neg_mul_neg]
      exact TreeR.lt_of_lt_of_le (alpha_margin b) (c109_sq_le_sq (TreeR.le_of_lt ha) hl)

theorem second_regional_both (j : TreeN) :
    commonThreshold b < E p (P p (SiblingCapture.recordCut c) (O (on p c b) (s (s o)+j))) ∧
    commonThreshold b < E p (P p (SiblingCapture.recordCut c) (O (off p c b) (s (s o)+j))) := by
    have h₁ := regional_energy_lower p c b (on p c b) (s o) j
    have h₂ := regional_energy_lower p c b (off p c b) (s o) j
    rw [run_one] at h₁ h₂
    exact ⟨TreeR.lt_of_lt_of_le (second_write_both p c b).1 h₁,
        TreeR.lt_of_lt_of_le (second_write_both p c b).2 h₂⟩

end CNNA.FundedStatistics
