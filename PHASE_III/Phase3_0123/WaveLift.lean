import Phase3_0122.WaveReadout
import ConsolidatedR61.HaarCauchySchwarz

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "D" => omegaHaarCompletion_difference g
local notation "S" => omegaHaarCompletion_scale g
local notation "Z" => omegaHaarCompletion_zero g

def p3iwExterior (P : R165Endo g) (x : H) : H := D x (P x)

def p3iwCompress (P Q : R165Endo g) (x : H) : H := P (Q (P x))

def p3iwLiftChannel (P Q : R165Endo g) (x : H) : H := P (Q (p3iwExterior g P x))

def p3iwLiftDual (P Q : R165Endo g) (x : H) : H := p3iwExterior g P (Q (P x))

theorem p3iw_exterior_selfAdjoint (P : R165Endo g) (hp : R165SelfAdjoint g P) :
    R165SelfAdjoint g (p3iwExterior g P) := by
  intro x y
  unfold p3iwExterior
  rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right, hp x y]

theorem p3iw_exterior_killed (P : R165Endo g) (hp : R165SelfAdjoint g P)
    (hi : ∀ x, P (P x) = P x) (x : H) : P (p3iwExterior g P x) = Z := by
  unfold p3iwExterior
  rw [r165SelfAdjoint_difference g P hp, hi x]
  exact (omegaHaarCompletion_difference_zero_iff g _ _).mpr rfl

theorem p3iw_exterior_idem (P : R165Endo g) (hp : R165SelfAdjoint g P)
    (hi : ∀ x, P (P x) = P x) (x : H) :
    p3iwExterior g P (p3iwExterior g P x) = p3iwExterior g P x := by
  change D (p3iwExterior g P x) (P (p3iwExterior g P x)) = _
  rw [p3iw_exterior_killed g P hp hi x]
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right,
    neg_zero, add_zero]

theorem p3iw_cross_adjoint (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q) (x y : H) :
    B (p3iwLiftChannel g P Q x) y = B x (p3iwLiftDual g P Q y) := by
  unfold p3iwLiftChannel p3iwLiftDual
  rw [hp, hq, p3iw_exterior_selfAdjoint g P hp]

theorem p3iw_cross_covariance (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q)
    (hi : ∀ x, P (P x) = P x) (hj : ∀ x, Q (Q x) = Q x) (x : H) :
    p3iwLiftChannel g P Q (p3iwLiftDual g P Q x) =
      D (p3iwCompress g P Q x) (p3iwCompress g P Q (p3iwCompress g P Q x)) := by
  unfold p3iwLiftChannel p3iwLiftDual
  rw [p3iw_exterior_idem g P hp hi]
  unfold p3iwExterior p3iwCompress
  rw [r165SelfAdjoint_difference g Q hq, r165SelfAdjoint_difference g P hp,
    hj (P x), hi (Q (P x))]

theorem p3iw_cross_gram (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q)
    (hi : ∀ x, P (P x) = P x) (hj : ∀ x, Q (Q x) = Q x) (x y : H) :
    B (p3iwLiftDual g P Q x) (p3iwLiftDual g P Q y) =
      B (D (p3iwCompress g P Q x) (p3iwCompress g P Q (p3iwCompress g P Q x))) y := by
  rw [← p3iw_cross_adjoint g P Q hp hq, p3iw_cross_covariance g P Q hp hq hi hj]

theorem p3iw_dual_energy_bound (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q) (hi : ∀ x, P (P x) = P x)
    (hj : ∀ x, Q (Q x) = Q x) (x y : H) :
    B (p3iwLiftChannel g P Q x) y * B (p3iwLiftChannel g P Q x) y ≤
      B (p3iwExterior g P x) (p3iwExterior g P x) *
        B (D (p3iwCompress g P Q y) (p3iwCompress g P Q (p3iwCompress g P Q y))) y := by
  have he : p3iwLiftChannel g P Q (p3iwExterior g P x) = p3iwLiftChannel g P Q x := by
    unfold p3iwLiftChannel
    rw [p3iw_exterior_idem g P hp hi x]
  have h := r61C_haarPair_cauchySchwarz g (p3iwExterior g P x) (p3iwLiftDual g P Q y)
  rw [← p3iw_cross_adjoint g P Q hp hq, he, p3iw_cross_gram g P Q hp hq hi hj] at h
  exact h

theorem p3iw_observation_kernel (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q) (x : H) :
    p3iwLiftChannel g P Q x = Z ↔ ∀ y, B x (p3iwLiftDual g P Q y) = 𝟘 := by
  constructor
  · intro hx y
    rw [← p3iw_cross_adjoint g P Q hp hq x y, hx, omegaHaarCompletion_pair_zero_left]
  · intro hx
    apply omegaHaarCompletion_pair_ext g
    intro y
    rw [omegaHaarCompletion_pair_comm g y (p3iwLiftChannel g P Q x),
      p3iw_cross_adjoint g P Q hp hq x y, hx y, omegaHaarCompletion_pair_zero_right]

private def va : PE := PE.var TreeN.zero
private def vb : PE := PE.var TreeN.one
private def vc : PE := PE.var TreeN.two
private def two : PE := PE.one + PE.one
private theorem readReverseCert :
    polyCheck (-(two*(two*va + -vb) + -vc) + -(-(two*vb + -vc)))
      ((two*two)*(vb + -va)) = true := by
  decide +kernel

theorem p3iw_read_reverse (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q) (hi : ∀ x, P (P x) = P x) (x : H) :
    D (P (p3dtWaveStep g P Q x)) (P (p3dtWaveStep g Q P x)) =
      S (omegaRealTwo * omegaRealTwo)
        (p3iwLiftChannel g P Q x) := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_difference_right,
    ← hp y (p3dtWaveStep g P Q x), ← hp y (p3dtWaveStep g Q P x)]
  unfold p3dtWaveStep
  rw [omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_neg_right,
    p3ds_fixed_left_reflect g P hp hi (r165ProjectorReflection g Q x) y,
    p3ds_reflection_read g Q (r165ProjectorReflection g P x) (P y),
    ← hq (P y) (r165ProjectorReflection g P x),
    p3ds_reflection_read g P x (Q (P y)), p3ds_fixed_left_reflect g P hp hi x y,
    p3ds_reflection_read g Q x (P y), hq (P y) (P x), hq (P y) x]
  unfold p3iwLiftChannel p3iwExterior
  rw [omegaHaarCompletion_pair_scale_right, ← hp y,
    r165SelfAdjoint_difference g Q hq, omegaHaarCompletion_pair_difference_right]
  unfold omegaRealTwo
  exact polyCheck_sound (lookup [B (P y) (Q (P x)), B (P y) (Q x), B (P y) x]) readReverseCert

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3iw_exterior_selfAdjoint
#print axioms LocalStar.Rootless.p3iw_exterior_killed
#print axioms LocalStar.Rootless.p3iw_exterior_idem
#print axioms LocalStar.Rootless.p3iw_cross_adjoint
#print axioms LocalStar.Rootless.p3iw_cross_covariance
#print axioms LocalStar.Rootless.p3iw_cross_gram
#print axioms LocalStar.Rootless.p3iw_dual_energy_bound
#print axioms LocalStar.Rootless.p3iw_observation_kernel
#print axioms LocalStar.Rootless.p3iw_read_reverse
#print axioms LocalStar.Rootless.p3iwExterior
#print axioms LocalStar.Rootless.p3iwCompress
#print axioms LocalStar.Rootless.p3iwLiftChannel
#print axioms LocalStar.Rootless.p3iwLiftDual
