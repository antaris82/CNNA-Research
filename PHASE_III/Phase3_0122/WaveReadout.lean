import Phase3_0121.LayerWave
import Rootless_Global.G659HaarTwistedLieBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "R" => r165ProjectorReflection g
local notation "A" => omegaHaarCompletion_add g
local notation "D" => omegaHaarCompletion_difference g
local notation "S" => omegaHaarCompletion_scale g
local notation "N" => omegaHaarCompletion_neg g

theorem p3dt_two_layer_full (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q) (hi : ∀ x, P (P x) = P x) (x : H) :
    A (P (R Q (R P x))) (P (R P (R Q x))) =
      D (S (omegaRealTwo*omegaRealTwo) (P (Q (P x)))) (S omegaRealTwo (P x)) := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_add_right,← hp y (R Q (R P x)),← hp y (R P (R Q x)),
    p3ds_two_layer_read g P Q hp hq hi x y,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    hp y (Q (P x)),hp y x]

def p3dtWaveStep (P Q : R165Endo g) (x : H) : H := N (R Q (R P x))

theorem p3dt_wave_inverse (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q) (hi : ∀ x, P (P x) = P x)
    (hj : ∀ x, Q (Q x) = Q x) (x : H) :
    p3dtWaveStep g Q P (p3dtWaveStep g P Q x) = x := by
  unfold p3dtWaveStep
  rw [r165SelfAdjoint_neg g (R Q) (r177Reflection_selfAdjoint g Q hq),
    r177Reflection_involution g Q hq hj,
    r165SelfAdjoint_neg g (R P) (r177Reflection_selfAdjoint g P hp),
    r177Reflection_involution g P hp hi]
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem p3dt_wave_centered_read (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q) (hi : ∀ x, P (P x) = P x) (x : H) :
    A (P (p3dtWaveStep g P Q x)) (P (p3dtWaveStep g Q P x)) =
      D (S omegaRealTwo (P x)) (S (omegaRealTwo*omegaRealTwo) (P (Q (P x)))) := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  unfold p3dtWaveStep
  rw [omegaHaarCompletion_pair_add_right,← hp y (N (R Q (R P x))),← hp y (N (R P (R Q x))),
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,← neg_add,
    p3ds_two_layer_read g P Q hp hq hi x y,neg_add,neg_neg,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,hp y x,hp y (Q (P x))]
  exact add_comm _ _

theorem p3dt_wave_adjacent_read (P Q : R165Endo g) (hp : R165SelfAdjoint g P)
    (hq : R165SelfAdjoint g Q) (hi : ∀ x, P (P x) = P x)
    (hj : ∀ x, Q (Q x) = Q x) (x : H) :
    A (P (p3dtWaveStep g P Q (p3dtWaveStep g P Q x))) (P x) =
      D (S omegaRealTwo (P (p3dtWaveStep g P Q x)))
        (S (omegaRealTwo*omegaRealTwo) (P (Q (P (p3dtWaveStep g P Q x))))) := by
  have h := p3dt_wave_centered_read g P Q hp hq hi (p3dtWaveStep g P Q x)
  rw [p3dt_wave_inverse g P Q hp hq hi hj x] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dt_two_layer_full
#print axioms LocalStar.Rootless.p3dtWaveStep
#print axioms LocalStar.Rootless.p3dt_wave_inverse
#print axioms LocalStar.Rootless.p3dt_wave_centered_read
#print axioms LocalStar.Rootless.p3dt_wave_adjacent_read
