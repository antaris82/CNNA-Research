import Rootless_Global.G594HaarBalancedShellProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
variable (s : OmegaOrientedEdge TreeN.zero → TreeR QStar) (t : TreeR QStar)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "N" => r164ShellNormal p F s
local notation "P" => r164ShellProjection p F s t

def p3bnShellDefect (U : H) : H :=
  omegaHaarCompletion_scale p (t * E U N) N

theorem p3bn_shell_defect_pair (U V : H) :
    E U (p3bnShellDefect p F s t V) = (t * E V N) * E U N := by
  unfold p3bnShellDefect
  rw [omegaHaarCompletion_pair_scale_right]

theorem p3bn_shell_defect_normal (hF : NodupL F)
    (ht : t * SComplex.sumRL F (fun e => s e * s e) = 𝟙) :
    p3bnShellDefect p F s t N = N := by
  unfold p3bnShellDefect
  rw [r164ShellNormal_sq p F hF,ht,omegaHaarCompletion_scale_one]

theorem p3bn_shell_defect_after_balance (hF : NodupL F)
    (ht : t * SComplex.sumRL F (fun e => s e * s e) = 𝟙) (U : H) :
    p3bnShellDefect p F s t (P U) = omegaHaarCompletion_zero p := by
  unfold p3bnShellDefect
  rw [r164ShellProjection_balance p F hF s t ht,mul_zero,omegaHaarCompletion_scale_zero]

theorem p3bn_shell_defect_energy (U V : H) :
    E U (r164EdgeProjection p F V) = E U (P V) + E U (p3bnShellDefect p F s t V) := by
  unfold r164ShellProjection p3bnShellDefect
  rw [omegaHaarCompletion_pair_difference_right]
  rw [add_assoc,neg_add_cancel,add_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bnShellDefect
#print axioms LocalStar.Rootless.p3bn_shell_defect_pair
#print axioms LocalStar.Rootless.p3bn_shell_defect_normal
#print axioms LocalStar.Rootless.p3bn_shell_defect_after_balance
#print axioms LocalStar.Rootless.p3bn_shell_defect_energy
