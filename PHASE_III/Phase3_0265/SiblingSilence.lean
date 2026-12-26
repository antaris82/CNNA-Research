import Phase3_0265.SiblingCapture

open CSR CRing TField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.SiblingCapture

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.first
local notation "hsite" => c.g.second
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "L" => mode p g c.l
local notation "Y" => ffLateralOut p hsite
local notation "R" => ffLateralOut p gR
local notation "J" => ffLateralIn p gR
local notation "G" => Radiative.step p c b
local notation "Q" => LoadedContact.pulse p c
local notation "VRun" => run p c b
local notation "I" => fresh p c.toPorts
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

theorem source_region_dark (w : Child (r248Arity (g).arity)) (j : TreeN) :
    P p (recordCut c) (mode p g w j) = Z p := by
    have hh := omegaHaarCompletion_reminimize_disjoint_zero p _ _ (mode p g w j)
        (r185AnchorDisjoint_symm _ _ (separated c w (gR).out))
    change P p (recordCut c) (P p (ffBufferRead (g).node (g).arity w) (mode p g w j)) = Z p at hh
    rw [show P p (ffBufferRead (g).node (g).arity w) (mode p g w j) = mode p g w j from ff_buffer_read_same p (g).node (g).arity w j] at hh
    exact hh

theorem region_blank (r u t : F) (d : TreeN) : P p (recordCut c) (Q r u t d) = Z p := by
    have hi : P p (recordCut c) (ffLateralIn p hsite d) = Z p := source_region_dark p c c.g.secondIn d
    unfold LoadedContact.pulse LoadedContact.loaded
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        source_region_dark,source_region_dark,hi,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]

theorem loaded_lane_dark (r u : F) (w : Child (r248Arity (gR).arity)) (j : TreeN) :
    B p (mode p gR w j) (LoadedContact.loaded p c r u) = 𝟘 := by
    have h₀ : B p (mode p gR w j) (L o) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (lane_orth p c c.l w o j)
    have h₂ : B p (mode p gR w j) (L (s (s o))) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (lane_orth p c c.l w (s (s o)) j)
    rw [LoadedContact.loaded,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,h₀,h₂,mul_zero,mul_zero,add_zero]

theorem unchanged_silent_next (r u : F) : next p c b (LoadedContact.loaded p c r u) = LoadedContact.loaded p c r u := by
    have hG : G (LoadedContact.loaded p c r u) = LoadedContact.loaded p c r u :=
        Radiative.ready p c b r u (s o)
    have ho (j : TreeN) : B p (Y (s o)) (L j) = 𝟘 :=
        ff_buffer_arms_orthogonal p (g).node (g).arity c.g.secondOut c.l
            (fun he => c.so (congrArg Child.idx he.symm)) (s o) j
    have hf : I (LoadedContact.loaded p c r u) = 𝟘 := by
        simp only [fresh,LoadedContact.loaded,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,ho,mul_zero,add_zero]
    have hr : B p (R o) (LoadedContact.loaded p c r u) = 𝟘 := loaded_lane_dark p c r u (gR).out o
    have hw : write p c (LoadedContact.loaded p c r u) = LoadedContact.loaded p c r u := by
        apply ff_outlet_rank_pass
        rw [omegaHaarCompletion_pair_difference_left]
        change I (LoadedContact.loaded p c r u) + -(B p (R o) (LoadedContact.loaded p c r u)) = 𝟘
        rw [hf,hr,neg_zero,add_zero]
    unfold next
    rw [hG,hw]
    apply ff_lateral_limit_off_bank
    intro j
    exact ⟨loaded_lane_dark p c r u (gR).out j,loaded_lane_dark p c r u (gR).inlet j⟩

theorem unchanged_silent (r u : F) (n : TreeN) : VRun (LoadedContact.loaded p c r u) n = LoadedContact.loaded p c r u := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change VRun (LoadedContact.loaded p c r u) (s n) = _
        rw [run_succ,ih,unchanged_silent_next]

theorem silent_region_dark (r u : F) (n : TreeN) : P p (recordCut c) (VRun (LoadedContact.loaded p c r u) n) = Z p := by
    rw [unchanged_silent,← LoadedContact.pulse_zero p c r u o,region_blank]

end CNNA.Radiative.SiblingCapture
