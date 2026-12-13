import Phase3_0104.BinaryAtoms
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "W" => R248Word TreeN.zero
local notation "M" => p3daBinaryMode o
local notation "H" => omegaHaarCompletion_pair o
local notation "A" => omegaHaarAngle o (r249Base o TreeN.zero)

theorem p3df_second_order_shell_entry (a d : OmegaHaarAnchorIndex) (u w v : W) :
    H (M v) (A d (cnnaBinaryShell o w (A a (M u)))) =
      H (A a (M u)) (M w) * H (M v) (A d (M w)) := by
  rw [cnna_binary_shell_rank_one o w]
  unfold omegaHaarAngle
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_scale_right]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3df_second_order_shell_entry
