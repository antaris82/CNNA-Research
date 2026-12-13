import Phase3_0198.GenesisDRPPhaseMeasure
import Phase3_0180.GenesisResponseComplementAtlas

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero

theorem ff_phase_cut_distance_budget (p : N) (a : OmegaHaarAnchorIndex)
    (T : H p → H p) (x y : H p)
    (hi : E p (D p (T x) (T y)) = E p (D p x y)) :
    E p (D p x y) = E p (P p a (D p (T x) (T y))) +
      E p (Q p a (D p (T x) (T y))) :=
    hi.symm.trans (omegaHaarCompletion_reminimize_pythagoras p a _)

theorem ff_phase_residual_difference (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    Q p a (D p x y) = D p (Q p a x) (Q p a y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    change B p z (D p (D p x y) (P p a (D p x y))) =
      B p z (D p (D p x (P p a x)) (D p y (P p a y)))
    rw [omegaHaarCompletion_reminimize_difference]
    simp only [omegaHaarCompletion_pair_difference_right, neg_add, neg_neg]
    exact add_add_add_comm _ _ _ _

theorem ff_phase_cut_preservation_no_residual_contrast (p : N) (a : OmegaHaarAnchorIndex)
    (T : H p → H p) (x y : H p)
    (hi : E p (D p (T x) (T y)) = E p (D p x y))
    (hp : E p (P p a (D p (T x) (T y))) = E p (D p x y)) :
    Q p a (T x) = Q p a (T y) := by
    have hb := ff_phase_cut_distance_budget p a T x y hi
    rw [hp] at hb
    have hz : E p (Q p a (D p (T x) (T y))) = 𝟘 :=
      CRing.add_left_cancel (hb.symm.trans (add_zero _).symm)
    have hq : Q p a (D p (T x) (T y)) = Z p := by
      apply (omegaHaarCompletion_pair_definite p _).mp
      rw [omegaHaarCompletion_pair_self,hz]
    rw [ff_phase_residual_difference] at hq
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp hq

theorem ff_phase_first_coordinate_not_autonomous (f : F → F)
    (h : ∀ u : r173RotationCoord, r173RotationUnit u →
      (r173RotationMul (r234Cos,r234Sin) u).1 = f u.1) : False := by
    have hu : r173RotationUnit (𝟘,𝟙) := by
      change (𝟘 : F)*𝟘+𝟙*𝟙 = 𝟙
      rw [zero_mul,one_mul,zero_add]
    have hv : r173RotationUnit (𝟘,-𝟙) := by
      change (𝟘 : F)*𝟘+(-𝟙)*(-𝟙) = 𝟙
      simp only [zero_mul,neg_mul,mul_neg,one_mul,neg_neg,zero_add]
    have he := (h (𝟘,𝟙) hu).trans (h (𝟘,-𝟙) hv).symm
    change r234Cos*𝟘 + -(r234Sin*𝟙) = r234Cos*𝟘 + -(r234Sin*(-𝟙)) at he
    simp only [mul_zero,mul_one,mul_neg,neg_neg,zero_add] at he
    have hn := TreeR.add_lt_add_right (-r234Sin) r234_sin_pos
    rw [zero_add,add_neg_cancel] at hn
    have hc := TreeR.lt_trans hn r234_sin_pos
    rw [he] at hc
    exact TreeR.lt_irrefl _ hc

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_phase_cut_distance_budget
#print axioms LocalStar.Rootless.ff_phase_residual_difference
#print axioms LocalStar.Rootless.ff_phase_cut_preservation_no_residual_contrast
#print axioms LocalStar.Rootless.ff_phase_first_coordinate_not_autonomous
