import Phase3_0265.DonorLedger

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
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "addV" => omegaHaarCompletion_add
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "A" => L o
local notation "J" => L (s (s o))
local notation "Y" => ffLateralOut p c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "U" => run p c b
local notation "T" => SiblingCapture.next p c b
local notation "Q" => SiblingCapture.recordCut c
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "R" => ffLateralOut p gR
local notation "q" => cl104Beta b
local notation "X" => twoInput p c b q
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

theorem prepared_energy (r d v t w : F) : E p (prepared p c r d v t w) = r*r+v*v+t*t+d*d+w*w := by
    let x := prepared p c r d v t w
    obtain ⟨hl,hd,hp,hi,_,_,hw,_⟩ := prepared_reads p c r d v t w
    have hj : B p J x = v := hp
    have hy : B p (Y o) x = t := hi
    change B p A x = r at hl
    change B p M x = d at hd
    change B p (W o) x = w at hw
    calc
        E p x = B p x x := (omegaHaarCompletion_pair_self p x).symm
        _ = B p (addV p (addV p (addV p (addV p (S p r A) (S p v J)) (S p t (Y o))) (S p d M)) (S p w (W o))) x := rfl
        _ = _ := by
            rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
                omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
                omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
                omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
                omegaHaarCompletion_pair_scale_left,hl,hj,hy,hd,hw]

theorem initial_funding : E p X = q*q+𝟙+𝟙+q*q+𝟙 := by
    unfold twoInput
    rw [prepared_energy,one_mul,neg_mul_neg,one_mul]

theorem blank_region (r d v t w : F) : P p Q (prepared p c r d v t w) = Z p := by
    have hy : P p Q (Y o) = Z p := SiblingCapture.source_region_dark p c c.g.secondOut o
    have hw : P p Q (W o) = Z p := SiblingCapture.source_region_dark p c c.g.secondIn o
    unfold prepared Radiative.arrived LoadedContact.loaded
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        SiblingCapture.source_region_dark p c c.l o,SiblingCapture.source_region_dark p c c.l (s (s o)),
        SiblingCapture.source_region_dark p c c.l (s (s (s o))),hy,hw,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem first_funding_spent : B p M X*B p M X = q*q ∧ B p M (H X)*B p M (H X) = 𝟘 := by
    obtain ⟨_,hd,_,_,_,_,_,_⟩ := prepared_reads p c q q 𝟙 𝟙 (-𝟙)
    change B p M X = q at hd
    rw [hd,(first_cycle p c b q).2.1,zero_mul]
    exact ⟨rfl,rfl⟩

theorem run_zero (x : V p) : U x o = x := rfl

theorem run_one (x : V p) : U x (s o) = H x := by
    rw [run_succ,run_zero]

theorem first_account_transfer : accounted p c (H X) = q*q+accounted p c X := by
    have h := interval_ledger p c b X (s o)
    obtain ⟨hi,hf⟩ := first_funding_spent p c b
    rw [run_one] at h
    rw [hi,hf,zero_add] at h
    exact h.symm

theorem two_cycle_total : E p (U X (s (s o))) = q*q+𝟙+𝟙+q*q+𝟙 := by
    rw [run_energy,initial_funding]

def silentLoaded (r v : F) := addV p (LoadedContact.loaded p c r v) (S p r M)

theorem spare_round_fixed (j : TreeN) : round p c.toPorts b (L j) = L j := by
    have hf (d : Bool) : ffLateralLimit p c.g.first d (L j) = L j := by
        have he := ff_lateral_other_cut_fixed p c.g.first d c.l c.fo c.fi (L j)
        rw [show P p (ffBufferRead c.g.first.node c.g.first.arity c.l) (L j) = L j from
            ff_buffer_read_same p c.g.first.node c.g.first.arity c.l j] at he
        exact he
    have hg : ffLateralLimit p c.g.second false (L j) = L j := by
        have he := ff_lateral_other_cut_fixed p c.g.second false c.l c.so c.si (L j)
        change ffLateralLimit p c.g.second false (P p (ffBufferRead c.g.first.node c.g.first.arity c.l) (L j)) = P p (ffBufferRead c.g.first.node c.g.first.arity c.l) (L j) at he
        rw [show P p (ffBufferRead c.g.first.node c.g.first.arity c.l) (L j) = L j from
            ff_buffer_read_same p c.g.first.node c.g.first.arity c.l j] at he
        exact he
    have hk : B p (cl104U p c.g.first c.k) (L j) = 𝟘 := Radiative.bank_orth p c j
    have h₁ : B p (ffLateralOut p c.g.first o) (L j) = 𝟘 := other_arm p c c.g.first.out o j (Ne.symm c.fo)
    have h₂ : B p (Y o) (L j) = 𝟘 := LoadedContact.slot_orth p c j
    unfold round CNNA.PaperFO6Concurrent.run
    rw [hf]
    unfold ewBridgeOutletStep
    rw [cl104_rot_spectator p c.g.first c.k b _ hk h₁,hf,
        cl104_rot_spectator p c.g.second c.k b _ hk h₂,hg]

theorem silent_original_fixed (r v : F) : G (silentLoaded p c r v) = silentLoaded p c r v := by
    let x := silentLoaded p c r v
    have hi : slot p c.toPorts x = 𝟘 := by
        have h₀ : slot p c.toPorts (LoadedContact.loaded p c r v) = 𝟘 := by
            rw [← LoadedContact.pulse_zero p c r v o]
            exact (LoadedContact.initialized p c r v 𝟘 o).2.2
        unfold x silentLoaded slot
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            show B p (Y o) (LoadedContact.loaded p c r v) = 𝟘 from h₀,
            LoadedContact.slot_orth,mul_zero,add_zero]
    rw [Radiative.quiet p c b _ hi]
    change round p c.toPorts b (silentLoaded p c r v) = silentLoaded p c r v
    unfold silentLoaded
    rw [round_add,LoadedContact.round_fixes,round_scale,spare_round_fixed]

theorem silent_step (r v : F) : H (silentLoaded p c r v) = silentLoaded p c r v := by
    let x := silentLoaded p c r v
    have hs (j : TreeN) : B p (R j) x = 𝟘 := by
        have h₁ : B p (R j) (LoadedContact.loaded p c r v) = 𝟘 := SiblingCapture.loaded_lane_dark p c r v (gR).out j
        have h₂ : B p (R j) M = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (SiblingCapture.out_source_orth p c c.l _ j)
        unfold x silentLoaded
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,h₁,h₂,mul_zero,add_zero]
    have ht (j : TreeN) : B p (ffLateralIn p gR j) x = 𝟘 := by
        have h₁ : B p (ffLateralIn p gR j) (LoadedContact.loaded p c r v) = 𝟘 := SiblingCapture.loaded_lane_dark p c r v (gR).inlet j
        have h₂ : B p (ffLateralIn p gR j) M = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (SiblingCapture.lane_orth p c c.l (gR).inlet _ j)
        unfold x silentLoaded
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,h₁,h₂,mul_zero,add_zero]
    have hy (j : TreeN) : B p (Y (s o)) (L j) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.l
            (fun he => c.so (congrArg Child.idx he.symm)) (s o) j
    have hf : fresh p c.toPorts x = 𝟘 := by
        unfold x silentLoaded fresh LoadedContact.loaded
        simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hy,mul_zero,add_zero]
    have hw : SiblingCapture.write p c x = x := by
        apply ff_outlet_rank_pass
        rw [omegaHaarCompletion_pair_difference_left]
        change fresh p c.toPorts x + -(B p (R o) x) = 𝟘
        rw [hf,hs,neg_zero,add_zero]
    have hL : ffLateralLimit p gR false x = x := ff_lateral_limit_off_bank p gR false x (fun j => ⟨hs j,ht j⟩)
    have he : B p A x = B p M x := by
        unfold x silentLoaded LoadedContact.loaded
        simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,LoadedContact.same,
            LoadedContact.apart p c (show o ≠ s (s o) by decide +kernel),LoadedContact.apart p c (show o ≠ s (s (s o)) by decide +kernel),
            LoadedContact.apart p c (show s (s (s o)) ≠ o by decide +kernel),LoadedContact.apart p c (show s (s (s o)) ≠ s (s o) by decide +kernel),mul_one,mul_zero,add_zero,zero_add]
    unfold next SiblingCapture.next
    rw [silent_original_fixed,hw,hL,swap_equal p c _ he]

theorem silent_run (r v : F) (n : TreeN) : U (silentLoaded p c r v) n = silentLoaded p c r v := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change U (silentLoaded p c r v) (s n) = _
        rw [run_succ,ih,silent_step]

end CNNA.Radiative.DonorReload
