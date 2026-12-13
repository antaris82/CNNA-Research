import Phase3_0120.ParallelLayers
import LocalStar.PolyIdentity

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "R" => r165ProjectorReflection g

theorem p3ds_reflection_read (P : R165Endo g) (x y : H) :
    B y (R P x) = omegaRealTwo * B y (P x) + -B y x := by
  unfold r165ProjectorReflection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem p3ds_fixed_left_reflect (P : R165Endo g) (hp : R165SelfAdjoint g P)
    (hi : ∀ x, P (P x) = P x) (x y : H) : B (P y) (R P x) = B (P y) x := by
  rw [p3ds_reflection_read,← hp (P y) x,hi y,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

private def va : PE := PE.var TreeN.zero
private def vb : PE := PE.var TreeN.one
private def vc : PE := PE.var TreeN.two
private def two : PE := PE.one + PE.one
private theorem layerCert :
    polyCheck ((two*(two*va + -vb) + -vc) + (two*vb + -vc)) ((two*two)*va + -(two*vc)) = true := by
  decide +kernel

theorem p3ds_two_layer_read (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q) (hi : ∀ x, P (P x) = P x) (x y : H) :
    B (P y) (R Q (R P x)) + B (P y) (R P (R Q x)) =
      (omegaRealTwo*omegaRealTwo)*B (P y) (Q (P x)) + -(omegaRealTwo*B (P y) x) := by
  rw [p3ds_fixed_left_reflect g P hp hi (R Q x) y,
    p3ds_reflection_read g Q (R P x) (P y),← hq (P y) (R P x),
    p3ds_reflection_read g P x (Q (P y)),p3ds_fixed_left_reflect g P hp hi x y,
    p3ds_reflection_read g Q x (P y),hq (P y) (P x),hq (P y) x]
  unfold omegaRealTwo
  exact polyCheck_sound (lookup [B (P y) (Q (P x)),B (P y) (Q x),B (P y) x]) layerCert

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ds_reflection_read
#print axioms LocalStar.Rootless.p3ds_fixed_left_reflect
#print axioms LocalStar.Rootless.p3ds_two_layer_read
