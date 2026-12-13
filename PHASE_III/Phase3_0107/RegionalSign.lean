import Phase3_0104.BinaryAtoms
import Phase3_0102.FixedArityDynamics

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize o
local notation "B" => omegaHaarCompletion_pair o
local notation "R" => omegaHaarCompletion_reflection o
local notation "d" => r249Deep o TreeN.zero TreeN.zero
local notation "Sh" => cnnaBinaryShell o

theorem p3de_binary_shell_commute (a : OmegaHaarAnchorIndex) (ha : a.b = TreeN.zero) (w : W) (X : H) :
    P a (Sh w X) = Sh w (P a X) := by
  unfold cnnaBinaryShell
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
    p3cz_same_arity_commute o a (d w) ha X,
    p3cz_same_arity_commute o a (d (p3daBinaryChild :: w)) ha X,
    p3cz_same_arity_commute o a (d (cnnaBinaryOne :: w)) ha X]

theorem p3de_binary_shell_reflection_commute (a : OmegaHaarAnchorIndex) (ha : a.b = TreeN.zero) (w : W) (X : H) :
    Sh w (R a X) = R a (Sh w X) := by
  unfold omegaHaarCompletion_reflection
  rw [r165SelfAdjoint_difference o (Sh w) (cnna_binary_shell_pair o w),
    r165SelfAdjoint_scale o (Sh w) (cnna_binary_shell_pair o w),
    p3de_binary_shell_commute o a ha w X]

theorem p3de_binary_signed_invariance (a : OmegaHaarAnchorIndex) (ha : a.b = TreeN.zero) (w : W) (X Y : H) :
    B (R a X) (r165ProjectorReflection o (Sh w) (R a Y)) = B X (r165ProjectorReflection o (Sh w) Y) := by
  unfold r165ProjectorReflection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    p3de_binary_shell_reflection_commute o a ha w Y,
    omegaHaarCompletion_reflection_pair,omegaHaarCompletion_reflection_pair,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3de_binary_shell_commute
#print axioms LocalStar.Rootless.p3de_binary_shell_reflection_commute
#print axioms LocalStar.Rootless.p3de_binary_signed_invariance
