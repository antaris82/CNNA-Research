import Phase3_0104.BinaryAtoms
import Phase3_0001.MultiPair
import Phase3_0099.RankFamilyBridge

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "S" => omegaHaarCompletion_scale g
local notation "D" => omegaHaarCompletion_difference g
local notation "threeQ" => (((𝟙 : QStar) + 𝟙) + 𝟙)
local notation "twoQ" => ((𝟙 : QStar) + 𝟙)
local notation "eighth" => (inv (twoQ*twoQ*twoQ))
local notation "sixth" => (inv (threeQ*twoQ))
local notation "quarter" => (inv (twoQ*twoQ))
local notation "q" => (r249Deep g TreeN.zero TreeN.one [cnnaBinaryOne])
local notation "q'" => (r249Deep g TreeN.zero TreeN.two [cnnaBinaryOne])
local notation "u" => (r249Eta g TreeN.zero [cnnaBinaryOne])

def p3dvDarkPacket : H := D (P q u) (S (TreeR.ofQ threeQ) (D (P q' u) (P q u)))

private theorem smallRead : B u (P q u) = TreeR.ofQ eighth := by
  have h := omegaHaarAngleMode_pair_projector g (r249Base g TreeN.zero) q _ u
    (r249_eta_angleMode g TreeN.zero TreeN.one (TreeN.zero_le _) [cnnaBinaryOne])
  have hu : B u u = 𝟙 := by rw [p3cw_eta_root, r249_eval_unit]
  have hl : r249Lambda TreeN.zero TreeN.one TreeN.one = eighth := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl
  change B u (P q u) = TreeR.ofQ (r249Lambda TreeN.zero TreeN.one TreeN.one) * B u u at h
  rw [hl, hu, mul_one] at h
  exact h

private theorem largeRead : B u (P q' u) = TreeR.ofQ sixth := by
  have h := omegaHaarAngleMode_pair_projector g (r249Base g TreeN.zero) q' _ u
    (r249_eta_angleMode g TreeN.zero TreeN.two (TreeN.zero_le _) [cnnaBinaryOne])
  have hu : B u u = 𝟙 := by rw [p3cw_eta_root, r249_eval_unit]
  have hl : r249Lambda TreeN.zero TreeN.two TreeN.one = sixth := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl
  change B u (P q' u) = TreeR.ofQ (r249Lambda TreeN.zero TreeN.two TreeN.one) * B u u at h
  rw [hl, hu, mul_one] at h
  exact h

theorem p3dv_dark_packet_fixed_read : B u (p3dvDarkPacket g) = 𝟘 := by
  unfold p3dvDarkPacket
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_right, smallRead, largeRead,
    ← TreeR.ofQ_neg, ← TreeR.ofQ_add, ← TreeR.ofQ_mul, ← TreeR.ofQ_neg,
    ← TreeR.ofQ_add, ← TreeR.ofQ_zero]
  apply congrArg TreeR.ofQ
  exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem p3dv_dark_packet_ternary_cut : P q (p3dvDarkPacket g) = P q u := by
  have hn := p3_same_path_anchor_nested g TreeN.zero TreeN.one TreeN.two [cnnaBinaryOne]
    (TreeN.le_succ TreeN.one)
  unfold p3dvDarkPacket
  rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_nested_down g q q' hn,
    omegaHaarCompletion_reminimize_idem]
  rw [(omegaHaarCompletion_difference_zero_iff g _ _).mpr rfl,
    omegaHaarCompletion_scale_zeroVector]
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right,
    neg_zero, add_zero]

theorem p3dv_dark_packet_reflection_read :
    B u (omegaHaarCompletion_reflection g q (p3dvDarkPacket g)) = TreeR.ofQ quarter := by
  rw [omegaHaarCompletion_pair_reflection_right, p3dv_dark_packet_ternary_cut, smallRead,
    p3dv_dark_packet_fixed_read, neg_zero, add_zero]
  have ht : omegaRealTwo = TreeR.ofQ twoQ := by
    unfold omegaRealTwo
    rw [TreeR.ofQ_add, TreeR.ofQ_one]
  rw [ht, ← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  exact of_decide_eq_true (inst := decEqK _ _) rfl

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dvDarkPacket
#print axioms LocalStar.Rootless.p3dv_dark_packet_fixed_read
#print axioms LocalStar.Rootless.p3dv_dark_packet_ternary_cut
#print axioms LocalStar.Rootless.p3dv_dark_packet_reflection_read
