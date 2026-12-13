import Phase3_0001.Dynamics

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

theorem p3b_forward_defect_energy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y Z : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_add p Z X = omegaHaarCompletion_add p
      (omegaHaarCompletion_responseStep p a d Y) (omegaHaarCompletion_responseStep p d a Y)) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p Z (omegaHaarCompletion_responseStep p a d Y)) =
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p Y (omegaHaarCompletion_responseStep p a d X)) := by
  rw [p3_wave_forward_defect p a d X Y Z h, omegaHaarCompletion_responseStep_energy]

theorem p3b_reverse_defect_energy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y Z : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_add p Z X = omegaHaarCompletion_add p
      (omegaHaarCompletion_responseStep p a d Y) (omegaHaarCompletion_responseStep p d a Y)) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p Z (omegaHaarCompletion_responseStep p d a Y)) =
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p Y (omegaHaarCompletion_responseStep p d a X)) := by
  rw [p3_wave_reverse_defect p a d X Y Z h, omegaHaarCompletion_responseStep_energy]

theorem p3b_wave_forward_exact_iff (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y Z : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_add p Z X = omegaHaarCompletion_add p
      (omegaHaarCompletion_responseStep p a d Y) (omegaHaarCompletion_responseStep p d a Y)) :
    Z = omegaHaarCompletion_responseStep p a d Y ↔ Y = omegaHaarCompletion_responseStep p a d X := by
  have hz (A B : OmegaHaarNamedEnergyCompletion p) :
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p A B) = 𝟘 ↔ A = B := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_definite,omegaHaarCompletion_difference_zero_iff]
  rw [← hz Z _,← hz Y _,p3b_forward_defect_energy p a d X Y Z h]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3b_forward_defect_energy
#print axioms LocalStar.Rootless.p3b_reverse_defect_energy
#print axioms LocalStar.Rootless.p3b_wave_forward_exact_iff
