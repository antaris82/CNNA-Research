import Phase3_0153.CrossingResidual
import Phase3_0201.FoilPrimitiveFeederBoundary
import Bridge.RealEvaluation
import Mathlib.Analysis.Real.Sqrt
-- CL-83 (claim b9d053b4e6204676bd5bb6de0ad7c3ab): accepted candidate OneCrossingDistance.lean, body verbatim; integrated as comparison module Bridge.OneCrossing.OneCrossingDistance.
-- No import line was renamed (single-file candidate); all other lines are unchanged.

open CSR CRing TreeR ListOps LocalStar.Rootless

namespace CNNAComparison

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "W" => p3psWord
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "er" => (fun p x => realValue (E p x))

private theorem eight_ninth_value : realValue (TreeR.ofQ cl48EightNinthQ) = (8:ℝ)/9 := by
  let q3 : QStar := 𝟙 + (𝟙+𝟙)
  have h3 : rationalValue q3 = 3 := by
    unfold q3
    rw [rational_add,rational_add,rational_one]
    norm_num
  have hn : q3 ≠ 𝟘 := by
    intro h
    rw [h,rational_zero] at h3
    norm_num at h3
  have h := congrArg rationalValue (TField.mul_inv_cancel' hn)
  rw [rational_mul,h3,rational_one] at h
  have hi : rationalValue (TField.inv q3) = 1/3 := by linarith only [h]
  rw [real_ofQ]
  change rationalValue (𝟙 + -((𝟙 * TField.inv q3) * (𝟙 * TField.inv q3))) = _
  simp only [rational_add,rational_neg,rational_mul,rational_one,hi]
  norm_num

theorem cl83_distance_from_retention (p : N) (q : A) (z y : H p)
    (hz : er p z = 1) (hy : er p y = 1) (hyq : P p q y = y)
    (hc : er p (P p q z) ≤ (8:ℝ)/9) :
    Real.sqrt (2-4*Real.sqrt 2/3) ≤ Real.sqrt (er p (D p z y)) := by
  dsimp only at hz hy hc ⊢
  have hs := (real_le _ _).mp (r61C_haarPair_cauchySchwarz p (P p q z) y)
  rw [real_mul,real_mul,omegaHaarCompletion_reminimize_selfAdjoint,hyq,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,hy,_root_.mul_one] at hs
  have hsq : realValue (B p z y)^2 ≤ (8:ℝ)/9 := by
    rw [pow_two]
    exact hs.trans hc
  have htwo := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have he : Real.sqrt ((8:ℝ)/9) = 2*Real.sqrt 2/3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [htwo]
  have hb := Real.le_sqrt_of_sq_le hsq
  rw [he] at hb
  apply Real.sqrt_le_sqrt
  rw [← omegaHaarCompletion_pair_self p (D p z y)]
  rw [omegaHaarCompletion_pair_difference_left p z y (D p z y)]
  simp only [omegaHaarCompletion_pair_difference_right,
    real_add,real_neg,omegaHaarCompletion_pair_comm p y z,omegaHaarCompletion_pair_self,hz,hy]
  linarith only [hb]

private theorem word_energy (p : N) (u : List A) (x : H p) :
    E p (W p u x) = E p x := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    change E p (W p u (R p a x)) = E p x
    rw [ih,omegaHaarCompletion_reflection_energy]

private theorem word_distance (p : N) (q a : A) (u v : List A) (x y : H p)
    (hx : er p x = 1) (hy : er p y = 1) (hxq : P p q x = Z p)
    (hyq : P p q y = y)
    (hu : ∀ k, InL k u → ffFoilCutCommutes p q k)
    (hv : ∀ k, InL k v → ffFoilCutCommutes p q k)
    (cap : ∀ s, P p q s = Z p →
      E p (P p q (R p a s)) ≤ TreeR.ofQ cl48EightNinthQ * E p s) :
    Real.sqrt (2-4*Real.sqrt 2/3) ≤
      Real.sqrt (er p (D p (W p v (R p a (W p u x))) y)) := by
  dsimp only at hx hy ⊢
  have hxu : P p q (W p u x) = Z p := by
    rw [ff_foil_primitive_word_commutes p q u hu,hxq,p3ps_word_zero]
  have hcu := (real_le _ _).mp (cap (W p u x) hxu)
  rw [real_mul,eight_ninth_value,word_energy,hx,_root_.mul_one] at hcu
  refine cl83_distance_from_retention p q _ y ?_ hy hyq ?_
  · dsimp only
    rw [word_energy,omegaHaarCompletion_reflection_energy,word_energy,hx]
  · dsimp only
    rw [ff_foil_primitive_word_commutes p q v hv,word_energy]
    exact hcu

section

variable (p : N) (b d : TreeN) (c : Child (r248Arity b)) (ρ : R248Word b)
local notation "a" => r249Base p b
local notation "q" => r249Deep p b d (c::ρ)

theorem cl83_dark_deep_word_distance (h : TreeN.PathLT b d) (u v : List A) (x y : H p)
    (hx : er p x = 1) (hy : er p y = 1) (hxq : P p q x = Z p) (hyq : P p q y = y)
    (hu : ∀ k, InL k u → ffFoilCutCommutes p q k)
    (hv : ∀ k, InL k v → ffFoilCutCommutes p q k) :
    Real.sqrt (2-4*Real.sqrt 2/3) ≤
      Real.sqrt (er p (D p (W p v (R p a (W p u x))) y)) :=
  word_distance p q a u v x y hx hy hxq hyq hu hv (cl48_dark_deep_retained_upper p b d c ρ h)

theorem cl83_dark_base_word_distance (h : TreeN.PathLT b d) (u v : List A) (x y : H p)
    (hx : er p x = 1) (hy : er p y = 1) (hxa : P p a x = Z p) (hya : P p a y = y)
    (hu : ∀ k, InL k u → ffFoilCutCommutes p a k)
    (hv : ∀ k, InL k v → ffFoilCutCommutes p a k) :
    Real.sqrt (2-4*Real.sqrt 2/3) ≤
      Real.sqrt (er p (D p (W p v (R p q (W p u x))) y)) :=
  word_distance p a q u v x y hx hy hxa hya hu hv (cl48_dark_base_retained_upper p b d c ρ h)

end
end CNNAComparison

#print axioms CNNAComparison.cl83_distance_from_retention
#print axioms CNNAComparison.cl83_dark_deep_word_distance
#print axioms CNNAComparison.cl83_dark_base_word_distance
