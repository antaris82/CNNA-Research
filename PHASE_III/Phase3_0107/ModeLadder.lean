import Phase3_0104.BinaryAtoms
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o p : OmegaNode TreeN.zero)
local notation "W" => R248Word TreeN.zero
local notation "node" => omegaSelectedWordNode TreeN.zero o

theorem p3de_binary_mode_reanchor (w : W) :
    p3daBinaryMode o w = omegaHaarCompletion_rebase (node w) o (p3daBinaryMode (node w) []) := by
  change r249Block o TreeN.zero w (r249Amplitude TreeN.zero p3daBinaryChild) =
    r248Ancestor o (node w) TreeN.zero (r249Amplitude TreeN.zero p3daBinaryChild)
  exact (r228_block_reanchor o (r249Base o TreeN.zero) w _ (r249_amp_balanced _ _)).trans
    (r249_ancestor_rebase o (node w) TreeN.zero _ (r249_amp_balanced _ _)).symm

theorem p3de_rebased_binary_mode (w : W) :
    omegaHaarCompletion_rebase (node w) p (p3daBinaryMode (node w) []) =
      omegaHaarCompletion_rebase o p (p3daBinaryMode o w) := by
  rw [p3de_binary_mode_reanchor o w, omegaHaarCompletion_rebase_comp]

theorem p3de_rebased_binary_mode_orth (u v : W) (h : u ≠ v) :
    omegaHaarCompletion_pair p
      (omegaHaarCompletion_rebase (node u) p (p3daBinaryMode (node u) []))
      (omegaHaarCompletion_rebase (node v) p (p3daBinaryMode (node v) [])) = 𝟘 := by
  rw [p3de_rebased_binary_mode o p u, p3de_rebased_binary_mode o p v,
    r252_rebase_pair, p3da_binary_mode_orth o u v h]

theorem p3de_rebased_binary_mode_unit (w : W) :
    omegaHaarCompletion_pair p
      (omegaHaarCompletion_rebase (node w) p (p3daBinaryMode (node w) []))
      (omegaHaarCompletion_rebase (node w) p (p3daBinaryMode (node w) [])) = 𝟙 := by
  rw [p3de_rebased_binary_mode o p w, r252_rebase_pair, p3da_binary_mode_unit]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3de_binary_mode_reanchor
#print axioms LocalStar.Rootless.p3de_rebased_binary_mode
#print axioms LocalStar.Rootless.p3de_rebased_binary_mode_orth
#print axioms LocalStar.Rootless.p3de_rebased_binary_mode_unit
