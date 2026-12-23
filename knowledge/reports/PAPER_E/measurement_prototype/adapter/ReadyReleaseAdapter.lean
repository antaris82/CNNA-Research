import ExclusiveSeedBudget
import Phase3_0185.GenesisDRPReadyCapacity
import Phase3_0185.GenesisDRPPhaseRelease

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.DotReadyReleaseAdapter

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Rest" => omegaHaarCompletion_residual
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Ready" => ffDRPPhaseReady
local notation "Armed" => ffDRPPhaseArmed
local notation "Record" => ffDRPPhaseRecord
local notation "Round" => ffDRPPhaseReleaseRound

theorem ready_energy (p : N) (g : FFLateralSite) : E p (Ready p g) = 𝟙+𝟙 := by
    unfold ffDRPPhaseReady ffDRPReleaseMode
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    rw [(ff_buffer_arm_gram p g.node (s (s (s (s o)))) _).1 _,
        (ff_buffer_arm_gram p g.node (s (s (s (s o)))) _).1 _]
    rw [ff_buffer_arms_orthogonal p g.node (s (s (s (s o)))) _ _ (by decide +kernel),
        ff_buffer_arms_orthogonal p g.node (s (s (s (s o)))) _ _ (by decide +kernel),add_zero,zero_add]

theorem same_ready_overlap (p : N) (C : H p → H p)
    (hp : ∀ x y, B p (C x) (C y)=B p x y) (r u : H p)
    (hf : C r=r) (hu : B p r u=𝟘) :
    B p r (C (A p r u)) = E p r := by
    rw [ff_drp_fixed_ready_overlap p C hp r _ hf,omegaHaarCompletion_pair_add_right,hu,
        add_zero,omegaHaarCompletion_pair_self]

theorem fixed_ready_not_pure_armed (p : N) (g : FFLateralSite) (C : H p → H p)
    (hp : ∀ x y, B p (C x) (C y)=B p x y)
    (a : OmegaHaarAnchorIndex) (u : H p)
    (hf : C (Ready p g)=Ready p g) (hu : B p (Ready p g) u=𝟘)
    (hr : P p a (Ready p g)=Ready p g) :
    P p a (C (A p (Ready p g) u)) ≠ Armed p g := by
    intro he
    have hh := same_ready_overlap p C hp (Ready p g) u hf hu
    have hh' : B p (Ready p g) (P p a (C (A p (Ready p g) u))) = E p (Ready p g) := by
      rw [← omegaHaarCompletion_reminimize_selfAdjoint,hr,hh]
    rw [he,omegaHaarCompletion_pair_comm,
      (ff_drp_phase_release_gram p g).2.2.2.1,ready_energy] at hh'
    have h₀ : (𝟘 : F) < 𝟙+𝟙 := by
      have hh := TreeR.add_le_add_right (𝟙 : F) (TreeR.le_of_lt TreeR.zero_lt_one)
      rw [zero_add] at hh
      exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one hh
    rw [← hh'] at h₀
    exact TreeR.lt_irrefl _ h₀

theorem moving_ready_residual (p : N) (C : H p → H p)
    (hp : ∀ x y, B p (C x) (C y)=B p x y)
    (a : OmegaHaarAnchorIndex) (r u : H p)
    (hu : B p r u=𝟘) (hr : 𝟘 < E p r)
    (hlocal : B p (C r) (P p a (C (A p r u))) = 𝟘) :
    E p r ≤ E p (Rest p a (C (A p r u))) := by
    have ht : B p (C r) (C (A p r u)) = E p r := by
      rw [hp,omegaHaarCompletion_pair_add_right,hu,add_zero,omegaHaarCompletion_pair_self]
    have hres : B p (C r) (Rest p a (C (A p r u))) = E p r := by
      rw [← omegaHaarCompletion_residual_decompose p a (C (A p r u)),omegaHaarCompletion_pair_add_right,
        hlocal,zero_add] at ht
      exact ht
    have hCS := r61C_haarPair_cauchySchwarz p (C r) (Rest p a (C (A p r u)))
    rw [hres,hp,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hCS
    apply TreeR.le_of_not_lt
    intro hn
    exact TreeR.not_lt_of_le hCS (TreeR.mul_lt_mul_of_pos_left hr hn)

theorem release_partial_exact (p : N) (g : FFLateralSite) (a b : F) :
    Round p g (A p (S p a (Ready p g)) (S p b (Armed p g))) =
    A p (S p a (Ready p g)) (S p b (Record p g (s o))) := by
    have hlin : ∀ x y, Round p g (A p (S p a x) (S p b y)) =
         A p (S p a (Round p g x)) (S p b (Round p g y)) := by
      intro x y
      unfold ffDRPPhaseReleaseRound ffDRPPhaseReleaseGate ffDRPDelayCell ffPairedLateralStep
      rw [ff_outlet_rank_add,ff_outlet_rank_scale,ff_outlet_rank_scale,
          ff_lateral_limit_add,ff_lateral_limit_scale,ff_lateral_limit_scale,
          ff_lateral_limit_add,ff_lateral_limit_scale,ff_lateral_limit_scale]
    rw [hlin,ff_drp_phase_release_round_ready,ff_drp_phase_release_round_armed]

theorem ready_reference_retained (p : N) (g : FFLateralSite) (b : F) :
    B p (Ready p g) (Round p g (A p (Ready p g) (S p b (Armed p g)))) = 𝟙+𝟙 := by
    apply (same_ready_overlap p (Round p g) (ff_drp_phase_release_round_pair p g)
      (Ready p g) (S p b (Armed p g)) (ff_drp_phase_release_round_ready p g) _).trans
    · exact ready_energy p g
    · rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p _ (Armed p g),
        (ff_drp_phase_release_gram p g).2.2.2.1,mul_zero]

end CNNA.DotReadyReleaseAdapter
