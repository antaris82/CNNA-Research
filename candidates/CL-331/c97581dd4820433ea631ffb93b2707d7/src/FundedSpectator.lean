import StabilityUniform
import TwoInletPreparation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.Radiative CNNA.Radiative.DonorReload
open CNNA.ContactTreeN (turn)

namespace CNNA.FundedStatistics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "U" => L (s (s (s (s o))))
local notation "Y" => ffLateralOut p c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "R" => ffLateralOut p gR
local notation "G" => CNNA.Radiative.step p c b
local notation "C" => CNNA.Radiative.contact p c
local notation "H" => next p c b
local notation "O" => run p c b
local notation "q" => cl104Beta b

def shifted (a : F) (x : V p) : V p := A p x (S p a U)

theorem spectator_left (j : TreeN) (h : j ≠ s (s (s (s o)))) : B p (L j) U = 𝟘 :=
    LoadedContact.apart p c h

theorem spectator_y (j : TreeN) : B p (Y j) U = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.l
        (fun he => c.so (congrArg Child.idx he.symm)) j _

theorem spectator_w (j : TreeN) : B p (W j) U = 𝟘 := LoadedContact.inlet_orth p c j _

theorem spectator_r (j : TreeN) : B p (R j) U = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (SiblingCapture.out_source_orth p c c.l _ j)

theorem probe_unchanged (a : F) (x z : V p) (h : B p z U = 𝟘) :
    B p z (shifted p c a x) = B p z x := by
    rw [shifted,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,h,mul_zero,add_zero]

theorem same_control (a : F) (x : V p) :
    LoadedContact.control p c (shifted p c a x) = LoadedContact.control p c x := by
    unfold LoadedContact.control LoadedContact.pilot slot
    rw [probe_unchanged p c a x _ (spectator_left p c _ (by decide +kernel)),
        probe_unchanged p c a x _ (spectator_y p c o)]

theorem same_feed (a : F) (x : V p) (n : TreeN) :
    LoadedContact.feed p c (shifted p c a x) n = LoadedContact.feed p c x n := by
    cases n with
    | nil => exact probe_unchanged p c a x _ (spectator_y p c o)
    | cons j n => exact probe_unchanged p c a x _ (spectator_w p c n)

theorem contact_shift (a : F) (x : V p) :
    C (shifted p c a x) = shifted p c a (C x) := by
    unfold CNNA.Radiative.contact
    rw [same_control]
    apply omegaHaarCompletion_pair_ext p
    intro z
    have h1 : B p U (L o) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (spectator_left p c _ (by decide +kernel))
    have h2 : B p U (cl104U p c.g.first c.k) = 𝟘 := CNNA.Radiative.spare p c _
    have ha : B p (shifted p c a x) (L o) = B p x (L o) := by
        rw [omegaHaarCompletion_pair_comm p (shifted p c a x),probe_unchanged p c a x _ (spectator_left p c _ (by decide +kernel)),
            omegaHaarCompletion_pair_comm p (L o)]
    have hk : B p (shifted p c a x) (cl104U p c.g.first c.k) = B p x (cl104U p c.g.first c.k) := by
        rw [omegaHaarCompletion_pair_comm p (shifted p c a x),probe_unchanged p c a x _ (CNNA.Radiative.bank_orth p c _),
            omegaHaarCompletion_pair_comm p (cl104U p c.g.first c.k)]
    unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction
    rw [ha,hk]
    unfold shifted
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,add_assoc,add_comm,add_left_comm]

theorem step_shift (a : F) (x : V p) : G (shifted p c a x) = shifted p c a (G x) := by
    unfold CNNA.Radiative.step
    rw [contact_shift]
    unfold shifted
    rw [round_add,round_scale,spare_round_fixed]

theorem write_shift (a : F) (x : V p) :
    SiblingCapture.write p c (shifted p c a x) = shifted p c a (SiblingCapture.write p c x) := by
    unfold SiblingCapture.write shifted
    rw [ff_outlet_rank_add,ff_outlet_rank_scale]
    have h : ffOutletRankReflection p 𝟙 (D p (Y (s o)) (R o)) U = U := by
        apply ff_outlet_rank_pass
        rw [omegaHaarCompletion_pair_difference_left,spectator_y,spectator_r,neg_zero,add_zero]
    rw [h]

theorem shift_lane (a : F) (x : V p) :
    ffLateralLimit p gR false (shifted p c a x) = shifted p c a (ffLateralLimit p gR false x) := by
    have h : ffLateralLimit p gR false U = U := by
        apply ff_lateral_limit_off_bank
        intro j
        exact ⟨spectator_r p c j,(omegaHaarCompletion_pair_comm _ _ _).trans
            (SiblingCapture.lane_orth p c c.l (gR).inlet _ j)⟩
    unfold shifted
    rw [ff_lateral_limit_add,ff_lateral_limit_scale,h]

theorem swap_shift (a : F) (x : V p) :
    swap p c (shifted p c a x) = shifted p c a (swap p c x) := by
    unfold swap shifted
    rw [ff_outlet_rank_add,ff_outlet_rank_scale]
    have h : ffOutletRankReflection p 𝟙 (D p M (L o)) U = U := by
        apply ff_outlet_rank_pass
        rw [omegaHaarCompletion_pair_difference_left,spectator_left p c _ (by decide +kernel),
            spectator_left p c _ (by decide +kernel),neg_zero,add_zero]
    rw [h]

theorem next_shift (a : F) (x : V p) : H (shifted p c a x) = shifted p c a (H x) := by
    unfold next SiblingCapture.next
    rw [step_shift,write_shift,shift_lane,swap_shift]

theorem run_shift (a : F) (x : V p) (n : TreeN) :
    O (shifted p c a x) n = shifted p c a (O x n) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change H (O (shifted p c a x) n) = _
        rw [ih,next_shift]
        rfl

end CNNA.FundedStatistics
