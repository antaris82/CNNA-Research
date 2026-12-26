import Phase3_0265.RecordRetention
import Phase3_0188.GenesisDRPSiblingRecord

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn_unit)

namespace CNNA.Radiative.FixedRecord

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "Y" => ffLateralOut p c.g.second
local notation "M" => L (s (s (s o)))
local notation "O" => Radiative.orbit p c b
local notation "G" => Radiative.step p c b
local notation "I" => fresh p c.toPorts
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

def region : OmegaHaarAnchorIndex := ffTailArm c.g.first.node c.g.first.arity c.l (s (s (s o)))

theorem region_mode : P p (region c) M = M :=
    ff_window_front_contains p c.g.first.node c.g.first.arity c.l _ _ (TreeN.le_refl _)

theorem region_read (x : V p) : B p M (P p (region c) x) = B p M x := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,region_mode]

theorem mode_out_orth (j : TreeN) : B p (Y j) M = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.l
        (fun e => c.so (congrArg Child.idx e.symm)) j (s (s (s o)))

theorem fixed_step (x : V p) : B p M (G x) = B p M x := by
    unfold Radiative.step Radiative.contact
    rw [LoadedContact.stationary]
    exact Radiative.untouched p c M x (LoadedContact.apart p c (by decide +kernel))
        (Radiative.spare p c _) _ (turn_unit _)

theorem fixed_orbit (x : V p) (n : TreeN) : B p M (O x n) = B p M x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p M (O x (s n)) = _
        rw [Radiative.orbit_succ,fixed_step,ih]

theorem blank_pulse (r u t : F) (d : TreeN) :
    B p M (LoadedContact.pulse p c r u t d) = 𝟘 := by
    have hi : B p M (ffLateralIn p c.g.second d) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (LoadedContact.inlet_orth p c d _)
    simp only [LoadedContact.pulse,LoadedContact.loaded,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,LoadedContact.apart p c (show s (s (s o)) ≠ o by decide +kernel),
        LoadedContact.apart p c (show s (s (s o)) ≠ s (s o) by decide +kernel),hi,mul_zero,add_zero]

theorem no_unmodified_write (r u t : F) (d n : TreeN) :
    B p M (P p (region c) (O (LoadedContact.pulse p c r u t d) n)) = 𝟘 := by
    rw [region_read,fixed_orbit,blank_pulse]

local notation "K" => D p (Y (s o)) M

def capture (x : V p) := ffOutletRankReflection p 𝟙 K x

theorem output_unit (j : TreeN) : B p (Y j) (Y j) = 𝟙 :=
    (ff_buffer_arm_gram p c.g.second.node c.g.second.arity c.g.second.out).1 j

theorem writer_norm : (𝟙 : F) * B p K K = 𝟙+𝟙 :=
    ff_outlet_matched_reflection p 𝟙 _ _
        (by rw [output_unit,one_mul])
        (by rw [output_unit,LoadedContact.same])
        ((omegaHaarCompletion_pair_comm _ _ _).trans (mode_out_orth p c _))

theorem capture_pair (x y : V p) : B p (capture p c x) (capture p c y) = B p x y :=
    ff_outlet_rank_pair p _ _ _ _ (writer_norm p c)

theorem capture_inverse (x : V p) : capture p c (capture p c x) = x :=
    ff_outlet_rank_involutive p _ _ _ (writer_norm p c)

theorem capture_energy (x : V p) : E p (capture p c x) = E p x := by
    rw [← omegaHaarCompletion_pair_self,capture_pair,omegaHaarCompletion_pair_self]

theorem capture_read (x : V p) : B p M (capture p c x) = I x := by
    unfold capture ffOutletRankReflection fresh
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        one_mul,omegaHaarCompletion_pair_difference_right,
        (omegaHaarCompletion_pair_comm p M (Y (s o))).trans (mode_out_orth p c _),
        LoadedContact.same,zero_add,omegaHaarCompletion_pair_difference_left,mul_neg,mul_one,
        neg_neg,add_comm (B p M x),add_assoc,neg_add_cancel,add_zero]

theorem capture_clear (x : V p) : I (capture p c x) = B p M x := by
    have h := capture_read p c (capture p c x)
    rw [capture_inverse] at h
    exact h.symm

theorem capture_silent (x : V p) (ha : I x = 𝟘) (hb : B p M x = 𝟘) : capture p c x = x := by
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_difference_left]
    change I x + -(B p M x) = 𝟘
    rw [ha,hb,neg_zero,add_zero]

theorem captured_fixed (x : V p) (j : TreeN) :
    B p M (P p (region c) (O (capture p c x) j)) = I x := by
    rw [region_read,fixed_orbit,capture_read]

theorem second_capture_overwrites (x : V p) :
    B p M (capture p c (capture p c x)) = B p M x := by rw [capture_inverse]

theorem capture_old_band (x : V p) (j : TreeN) :
    B p (Y (s (s j))) (capture p c x) = B p (Y (s (s j))) x := by
    have hn : s (s j) ≠ s o := by intro h; have h' := TreeN.succ_injective h; cases h'
    have hh : B p (Y (s (s j))) (Y (s o)) = 𝟘 := (ff_buffer_arm_gram p c.g.second.node c.g.second.arity c.g.second.out).2 (s (s j)) (s o) hn
    unfold capture ffOutletRankReflection
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,hh,mode_out_orth,neg_zero,add_zero,mul_zero,neg_zero,add_zero]

theorem old_band_after_capture (x : V p) (n j : TreeN) :
    B p (Y (s (s (n+j)))) (O (capture p c x) j) = B p (Y (s (s n))) x := by
    induction j with
    | nil => change B p (Y (s (s (n+o)))) (capture p c x) = _; rw [TreeN.add_zero,capture_old_band]
    | cons h j ih =>
        cases h
        change B p (Y (s (s (n+s j)))) (O (capture p c x) (s j)) = _
        rw [TreeN.add_succ,Radiative.orbit_succ,Radiative.no_rewrite,ih]

theorem prefix_record (x y : V p) (h n j : TreeN) (he : Radiative.equalPrefix p c x y h)
    (hn : TreeN.PathLT n h) :
    B p M (P p (region c) (O (capture p c (O x (s n))) j)) =
        B p M (P p (region c) (O (capture p c (O y (s n))) j)) := by
    rw [captured_fixed,captured_fixed,Radiative.prefix_fresh_read p c b x y h n he hn]

local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "Q" => LoadedContact.pulse p c
local notation "R" => LoadedContact.loaded p c

theorem matched_fresh (d : TreeN) : I (O (Q q 𝟙 𝟙 d) (s (s d))) = a * (𝟙+q*q) := by
    have hrad := Radiative.radiating p c b q 𝟙 𝟙 d o
    rw [TreeN.add_zero] at hrad
    rw [hrad]
    change I (round p c.toPorts b (Radiative.sent p c q 𝟙 𝟙)) = _
    let x := Radiative.sent p c q 𝟙 𝟙
    have h := Radiative.discharge p c q 𝟙 𝟙
    dsimp only at h
    rw [one_mul,CNNA.ContactTreeN.turn_one] at h
    have hb : bank p c.toPorts x = q := by
        change bank p c.toPorts x = _
        have hv := h.2.1
        change bank p c.toPorts x = 𝟙*q+𝟘*𝟘 at hv
        rwa [one_mul,zero_mul,add_zero] at hv
    have hs : slot p c.toPorts x = 𝟙 := h.2.2.2.1
    have hr : record p c.toPorts x = 𝟘 := by
        unfold x Radiative.sent
        exact (Radiative.preserve p c _).1.trans (Radiative.at_slot p c q 𝟙 𝟙).2.2.2.2.1
    rw [(round_reads p c.toPorts b x).2.1,drive,hb,hr,hs,mul_zero,neg_zero,add_zero,mul_one,
        ← mul_assoc,mul_comm q a,mul_assoc,left_distrib,mul_one,add_comm]

theorem matched_positive (d : TreeN) : 𝟘 < I (O (Q q 𝟙 𝟙 d) (s (s d))) := by
    rw [matched_fresh]
    have hp : (𝟘 : F) < 𝟙+q*q :=
        TreeR.lt_of_lt_of_le TreeR.zero_lt_one (by
            have h := TreeR.add_le_add_left 𝟙 (c109_mul_self_nonneg q)
            rwa [add_zero] at h)
    exact TreeR.mul_pos (CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b) hp

theorem matched_region_positive (d j : TreeN) :
    𝟘 < B p M (P p (region c) (O (capture p c (O (Q q 𝟙 𝟙 d) (s (s d)))) j)) := by
    rw [captured_fixed]
    exact matched_positive p c b d

theorem fixed_region_energy_lower (x : V p) (j : TreeN) :
    I x * I x ≤ E p (P p (region c) (O (capture p c x) j)) := by
    have hh := r61C_haarPair_cauchySchwarz p M (P p (region c) (O (capture p c x) j))
    rw [captured_fixed,LoadedContact.same,one_mul,omegaHaarCompletion_pair_self] at hh
    exact hh

theorem silent_capture (r u : F) (n : TreeN) : capture p c (O (R r u) n) = O (R r u) n := by
    rw [Radiative.ready]
    have ho (j : TreeN) : B p (Y (s o)) (L j) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.l
            (fun he => c.so (congrArg Child.idx he.symm)) (s o) j
    have ha : I (R r u) = 𝟘 := by
        simp only [fresh,LoadedContact.loaded,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,ho,mul_zero,add_zero]
    have hb : B p M (R r u) = 𝟘 := by
        rw [← LoadedContact.pulse_zero p c r u o]
        exact blank_pulse p c r u 𝟘 o
    exact capture_silent p c _ ha hb

end CNNA.Radiative.FixedRecord
