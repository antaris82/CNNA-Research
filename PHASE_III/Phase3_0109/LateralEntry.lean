import Phase3_0108.SecondOrderReadout
import Phase3_0108.TernaryProfiles

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "c" => p3daBinaryChild
local notation "j" => cnnaBinaryOne
local notation "B" => omegaHaarCompletion_pair o
local notation "M" => p3daBinaryMode o
local notation "A" => omegaHaarAngle o (r249Base o TreeN.zero)
local notation "Q" => r249Deep o TreeN.zero TreeN.one

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem p3dg_lateral_shell_entry :
    B (M [j]) (A (Q [c,j]) (cnnaBinaryShell o [] (A (Q [c,c]) (M [c])))) =
      TreeR.ofQ (-(eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))) := by
  rw [p3df_second_order_shell_entry o (Q [c,c]) (Q [c,j]) [c] [] [j],
    omegaHaarAngle_selfAdjoint o (r249Base o TreeN.zero) (Q [c,c]),
    cnnaMixedBinaryEdgeEntry o TreeN.one [] c,cnnaMixedBinaryEdgeEntry o TreeN.one [] j,← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  have h₁ : inv (𝟙 + 𝟙) * r249Amplitude TreeN.zero c (p3daBinaryChild).idx * r248CEnergy TreeN.zero TreeN.one =
      eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) := of_decide_eq_true (inst := decEqK _ _) rfl
  have h₂ : inv (𝟙 + 𝟙) * r249Amplitude TreeN.zero c (cnnaBinaryOne).idx * r248CEnergy TreeN.zero TreeN.one =
      -eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) := of_decide_eq_true (inst := decEqK _ _) rfl
  rw [h₁,h₂,mul_neg,← eps_add]
  rfl

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dg_lateral_shell_entry
