import Phase3_0271.TrackingScalar
import Phase3_0271.WindowSpan

/-!
Draft by the reviewer (Claude).  Lamp weight of a fresh element after one
contact at arbitrary control: the partial release is exactly `yield (k*x)`.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperEWindow
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i4" => s (s (s (s o)))
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "J" => c109Half
local notation "Ready" => ffDRPPhaseReady
local notation "Armed" => ffDRPPhaseArmed
local notation "Record" => ffDRPPhaseRecord
local notation "Round" => ffDRPPhaseReleaseRound
local notation "Root" => r84C_sqrtR

private theorem diff' (p : N) (v w : H p) : D p v w = A p v (S p (-𝟙) w) := by
  apply omegaHaarCompletion_pair_ext
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

theorem fresh_lamp (p : N) (g : FFLateralSite) (k x : F) :
    lamp p g (contact p g k x (Ready p g)) = yield (k*x) := by
  have hw : B p (normal p g (k*x)) (Ready p g) = Root (response (k*x)) * (𝟙+𝟙) := by
    rw [normal,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,ready_norm,(ff_drp_phase_release_gram p g).2.2.2.1,
      mul_zero,neg_zero,add_zero]
  have hj : J*(Root (response (k*x))*(𝟙+𝟙)) = Root (response (k*x)) := by
    rw [mul_left_comm,left_distrib,mul_one,c109_half_double,mul_one]
  have hr : P p (lampCut g) (Ready p g) = omegaHaarCompletion_zero p :=
    (ff_drp_phase_release_initial_dark p g).1
  have hc : P p (lampCut g) (Record p g (s o)) = ffDRPReleaseMode p g ⟨s (s o),by decide +kernel⟩ (s o) :=
    (ff_drp_phase_release_record_cut p g (s o)).2
  have hm : B p (ffDRPReleaseMode p g ⟨s (s o),by decide +kernel⟩ (s o))
      (ffDRPReleaseMode p g ⟨s (s o),by decide +kernel⟩ (s o)) = 𝟙 :=
    (ff_buffer_arm_gram p g.node i4 ⟨s (s o),by decide +kernel⟩).1 (s o)
  unfold lamp contact gate ffOutletRankReflection
  rw [hw,hj]
  unfold normal
  rw [diff',round_add,ff_drp_phase_release_round_ready,round_scale,round_scale,
      diff',round_add,round_scale,ff_drp_phase_release_round_ready,
      round_scale,round_scale,ff_drp_phase_release_round_armed,
      ← omegaHaarCompletion_pair_self]
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hr,hc,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right,hm,
    mul_zero,zero_add,mul_one,one_mul,neg_mul,mul_neg,neg_neg]
  rw [mul_left_comm (Root ((𝟙+𝟙) + -response (k*x))),← mul_assoc,
    r84C_sqrtR_square _ (response_lo _),r84C_sqrtR_square _ (second_slack _)]
  rfl

end CNNA.PaperEWindow
