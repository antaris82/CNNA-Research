import Phase3_0265.SiblingRun
import Phase3_0265.SiblingInverse
import Phase3_0185.GenesisDRPMatchedLoading
import Phase3_0186.GenesisDRPBankNoDrain

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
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
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "A" => L o
local notation "Y" => ffLateralOut p c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "G" => Radiative.step p c b
local notation "T" => SiblingCapture.next p c b
local notation "I" => fresh p c.toPorts
local notation "K" => D p M A
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

def swap (x : V p) := ffOutletRankReflection p 𝟙 K x

theorem swap_norm : (𝟙 : F) * B p K K = 𝟙+𝟙 :=
    ff_outlet_matched_reflection p 𝟙 _ _ (by rw [LoadedContact.same,one_mul])
        (by rw [LoadedContact.same,LoadedContact.same]) (LoadedContact.apart p c (by decide +kernel))

theorem swap_pair (x y : V p) : B p (swap p c x) (swap p c y) = B p x y :=
    ff_outlet_rank_pair p _ _ _ _ (swap_norm p c)

theorem swap_inverse (x : V p) : swap p c (swap p c x) = x :=
    ff_outlet_rank_involutive p _ _ _ (swap_norm p c)

theorem reserve_read (x : V p) : B p A (swap p c x) = B p M x := by
    unfold swap ffOutletRankReflection
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        one_mul,omegaHaarCompletion_pair_difference_right,LoadedContact.apart p c (show o ≠ s (s (s o)) by decide +kernel),
        LoadedContact.same,zero_add,omegaHaarCompletion_pair_difference_left,mul_neg,mul_one,
        neg_neg,add_comm (B p A x),add_assoc,neg_add_cancel,add_zero]

theorem donor_read (x : V p) : B p M (swap p c x) = B p A x := by
    have h := reserve_read p c (swap p c x)
    rw [swap_inverse] at h
    exact h.symm

theorem swap_untouched (z x : V p) (hM : B p z M = 𝟘) (hA : B p z A = 𝟘) : B p z (swap p c x) = B p z x := by
    unfold swap ffOutletRankReflection
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,hM,hA,neg_zero,add_zero,mul_zero,neg_zero,add_zero]

theorem swap_equal (x : V p) (he : B p A x = B p M x) : swap p c x = x := by
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_difference_left,he,add_neg_cancel]

theorem swap_local_balance (x : V p) :
    B p A (swap p c x)*B p A (swap p c x)+B p M (swap p c x)*B p M (swap p c x) = B p A x*B p A x+B p M x*B p M x := by
    rw [reserve_read,donor_read,add_comm]

def next (x : V p) := swap p c (T x)

def previous (x : V p) := SiblingCapture.previous p c b (swap p c x)

def run (x : V p) (n : TreeN) := UnaryPath.iterate (next p c b) n x

local notation "U" => run p c b
local notation "H" => next p c b

theorem inverse (x : V p) : previous p c b (H x) = x ∧ H (previous p c b x) = x := by
    constructor
    · unfold previous next
      rw [swap_inverse]
      exact (SiblingCapture.reversible p c b x).1
    · unfold next previous
      rw [(SiblingCapture.reversible p c b _).2,swap_inverse]

theorem next_energy (x : V p) : E p (H x) = E p x := by
    unfold next
    rw [← omegaHaarCompletion_pair_self,swap_pair,omegaHaarCompletion_pair_self,SiblingCapture.next_energy]

theorem old_donor_stationary (x : V p) : B p M (T x) = B p M x := by
    unfold SiblingCapture.next
    rw [SiblingCapture.source_read_after_route p c c.l (s (s (s o))) _ (SiblingCapture.other_arm_dark p c c.l _ c.so),
        FixedRecord.fixed_step]

theorem next_reserve (x : V p) : B p A (H x) = B p M x := by
    unfold next
    rw [reserve_read,old_donor_stationary]

theorem next_donor (x : V p) : B p M (H x) = B p A (Radiative.contact p c x) := by
    unfold next
    rw [donor_read]
    have he := (SiblingCapture.next_source_core p c b x).1
    rw [he,Radiative.step,LoadedContact.stationary]

theorem register_untouched (x : V p) (j : TreeN) : B p (R j) (swap p c x) = B p (R j) x :=
    swap_untouched p c _ _ ((omegaHaarCompletion_pair_comm _ _ _).trans (SiblingCapture.out_source_orth p c c.l _ j))
        ((omegaHaarCompletion_pair_comm _ _ _).trans (SiblingCapture.out_source_orth p c c.l o j))

theorem next_fresh_record (x : V p) : B p (R (s o)) (H x) = I (G x) := by
    unfold next
    rw [register_untouched,SiblingCapture.next_fresh_record]

theorem next_protected (x : V p) (j : TreeN) : B p (R (s (s j))) (H x) = B p (R (s j)) x := by
    unfold next
    rw [register_untouched,SiblingCapture.next_protected]

theorem run_succ (x : V p) (n : TreeN) : U x (s n) = H (U x n) := rfl

theorem permanent (x : V p) (n j : TreeN) :
    B p (R (s j)) (P p (SiblingCapture.recordCut c) (U x (s n+j))) = I (G (U x n)) := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,SiblingCapture.regional_mode]
    induction j with
    | nil =>
        change B p (R (s o)) (U x (s n+o)) = _
        rw [TreeN.add_zero,run_succ,next_fresh_record]
    | cons h j ih =>
        cases h
        change B p (R (s (s j))) (U x (s n+s j)) = _
        rw [TreeN.add_succ,run_succ,next_protected,ih]

theorem regional_energy_lower (x : V p) (n j : TreeN) :
    I (G (U x n))*I (G (U x n)) ≤ E p (P p (SiblingCapture.recordCut c) (U x (s n+j))) := by
    have h := r61C_haarPair_cauchySchwarz p (R (s j)) (P p (SiblingCapture.recordCut c) (U x (s n+j)))
    rw [permanent,SiblingCapture.out_unit,one_mul,omegaHaarCompletion_pair_self] at h
    exact h

theorem run_energy (x : V p) (n : TreeN) : E p (U x n) = E p x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change E p (U x (s n)) = _
        rw [run_succ,next_energy,ih]

end CNNA.Radiative.DonorReload
