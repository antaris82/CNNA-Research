import NoSaturation
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit CNNA.PaperETrain
local notation "J" => c109Half
local notation "Root" => r84C_sqrtR

private theorem need_response {z : F} (h : response z = 𝟙) : 𝟙 ≤ z := by
  apply TreeR.le_of_not_lt
  intro hl
  have hp : (𝟘:F) < response z := by rw [h]; exact TreeR.zero_lt_one
  have hx : (𝟘:F) < z := Scalar.lt_of_lt_clampR TOField.zero_le_one (TOField.le_refl _) hp
  have hh : response z = z := r84C_clampR_fixed 𝟙 TOField.zero_le_one z
    (TreeR.le_of_lt hx) (TreeR.le_of_lt hl)
  exact TreeR.lt_irrefl _ (hh.symm.trans h ▸ hl)

theorem need_gain (p : N) (g : FFLateralSite) (K x : F)
    (h : contact p g K x (Ready p g) = Rec p g u) : 𝟙 ≤ K*x := by
  have he : B p (gate p g K x (Ready p g)) (Ready p g) = 𝟘 := by
    rw [← ff_drp_phase_release_round_pair p g,ff_drp_phase_release_round_ready,
      ← CNNA.PaperEWindow.contact,h,omegaHaarCompletion_pair_comm,ready_record]
  have hw : B p (normal p g (K*x)) (Ready p g) = Root (response (K*x)) * (𝟙+𝟙) := by
    rw [normal,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,ready_norm,(ff_drp_phase_release_gram p g).2.2.2.1,
      mul_zero,neg_zero,add_zero]
  have hj : J*(Root (response (K*x))*(𝟙+𝟙)) = Root (response (K*x)) := by
    rw [mul_left_comm,left_distrib,mul_one,c109_half_double,mul_one]
  rw [gate,ffOutletRankReflection,omegaHaarCompletion_pair_difference_left,ready_norm,
    omegaHaarCompletion_pair_scale_left,hw,hj,← mul_assoc,
    r84C_sqrtR_square _ (response_lo _)] at he
  have ha := congrArg (fun y : F => y + (response (K*x) * (𝟙+𝟙))) he
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at ha
  have hb := congrArg (fun y : F => J*y) ha
  rw [mul_left_comm J (response _),left_distrib,mul_one,c109_half_double,mul_one] at hb
  exact need_response hb.symm

end CNNA.PaperEActivation
