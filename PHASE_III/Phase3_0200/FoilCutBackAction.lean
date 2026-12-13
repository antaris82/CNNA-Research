import Phase3_0200.FoilRegionalNative

open CSR CRing TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "C" => ffFoilAdjacentChart
local notation "U" => omegaHaarCompletion_responseIterate

theorem ff_foil_cut_residual_chart (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    Q p (r249Base p b) (C p b c x y) = C p b c 𝟘 y := by
  unfold omegaHaarCompletion_residual
  rw [ff_foil_base_cut_on_chart]
  unfold ffFoilAdjacentChart omegaHaarSpectralPlane
  rw [omegaHaarCompletion_scale_zero, omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_add_zero, omegaHaarCompletion_zero_add,
    omegaHaarCompletion_add_comm p (omegaHaarCompletion_scale p x _) _,
    omegaHaarCompletion_add_assoc, omegaHaarCompletion_add_neg_cancel,
    omegaHaarCompletion_add_zero]

theorem ff_foil_cut_mirror_visible (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    P p (r249Base p b) (C p b c x y) = P p (r249Base p b) (C p b c x (-y)) := by
  rw [ff_foil_base_cut_on_chart, ff_foil_base_cut_on_chart]

theorem ff_foil_cut_mirror_residual (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    Q p (r249Base p b) (C p b c x (-y)) =
      omegaHaarCompletion_neg p (Q p (r249Base p b) (C p b c x y)) := by
  rw [ff_foil_cut_residual_chart, ff_foil_cut_residual_chart]
  unfold ffFoilAdjacentChart omegaHaarSpectralPlane
  rw [omegaHaarCompletion_scale_zero, omegaHaarCompletion_zero_add,
    omegaHaarCompletion_zero_add]
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_neg_pinned, omegaHaarCompletion_scale_pinned,
    omegaHaarCompletion_scale_pinned]
  apply omegaPinnedReal_ext
  intro v
  rw [omegaPinnedRealNeg_potential, omegaPinnedRealScale_potential,
    omegaPinnedRealScale_potential, neg_mul]

theorem ff_foil_cut_mirror_all_labeled_even (p : N) (b : TreeN) (c : Child (r248Arity b))
    (x y : F) {V : Type} (out inside : OmegaHaarNamedEnergyCompletion p → V)
    (he : ∀ z, out (omegaHaarCompletion_neg p z) = out z) :
    (inside (P p (r249Base p b) (C p b c x y)), out (Q p (r249Base p b) (C p b c x y))) =
      (inside (P p (r249Base p b) (C p b c x (-y))), out (Q p (r249Base p b) (C p b c x (-y)))) := by
  apply Prod.ext
  · exact congrArg inside (ff_foil_cut_mirror_visible p b c x y)
  · change out (Q p (r249Base p b) (C p b c x y)) =
      out (Q p (r249Base p b) (C p b c x (-y)))
    rw [ff_foil_cut_mirror_residual, he]

def ffFoilCutEnergy (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN)
    (z : OmegaHaarNamedEnergyCompletion p) : F :=
  let v := (ffFoilAdjacentRead p b c
    (P p (r249Base p b) (U p (r249Base p b) (r249Deep p b (TreeN.succ b) [c]) n z))).1
  v*v

theorem ff_foil_cut_mirror_labeled_energy (p : N) (b : TreeN) (c : Child (r248Arity b))
    (n m : TreeN) (x y : F) :
    (ffFoilCutEnergy p b c n (P p (r249Base p b) (C p b c x y)),
     ffFoilCutEnergy p b c m (Q p (r249Base p b) (C p b c x y))) =
    (ffFoilCutEnergy p b c n (P p (r249Base p b) (C p b c x (-y))),
     ffFoilCutEnergy p b c m (Q p (r249Base p b) (C p b c x (-y)))) := by
  apply Prod.ext
  · exact congrArg (ffFoilCutEnergy p b c n) (ff_foil_cut_mirror_visible p b c x y)
  · change ffFoilCutEnergy p b c m (Q p (r249Base p b) (C p b c x y)) =
      ffFoilCutEnergy p b c m (Q p (r249Base p b) (C p b c x (-y)))
    rw [ff_foil_cut_residual_chart, ff_foil_cut_residual_chart]
    unfold ffFoilCutEnergy
    rw [ff_foil_base_cut_iterate_read, ff_foil_base_cut_iterate_read]
    change ((r240Powers (ffFoilAdjacentCoord b) m).1*𝟘 + -((r240Powers (ffFoilAdjacentCoord b) m).2*y)) *
        ((r240Powers (ffFoilAdjacentCoord b) m).1*𝟘 + -((r240Powers (ffFoilAdjacentCoord b) m).2*y)) =
      ((r240Powers (ffFoilAdjacentCoord b) m).1*𝟘 + -((r240Powers (ffFoilAdjacentCoord b) m).2*(-y))) *
        ((r240Powers (ffFoilAdjacentCoord b) m).1*𝟘 + -((r240Powers (ffFoilAdjacentCoord b) m).2*(-y)))
    simp only [mul_zero, zero_add, mul_neg, neg_mul, neg_neg]

theorem ff_foil_cut_coherent_recombine (p : N) (b : TreeN) (c : Child (r248Arity b))
    (n : TreeN) (x y : F) :
    ffFoilCutEnergy p b c n (omegaHaarCompletion_add p
      (P p (r249Base p b) (C p b c x y)) (Q p (r249Base p b) (C p b c x y))) =
      ffFoilCutEnergy p b c n (C p b c x y) :=
  congrArg (ffFoilCutEnergy p b c n)
    (omegaHaarCompletion_residual_decompose p (r249Base p b) (C p b c x y))

theorem ff_foil_cut_coherent_mirror_energy (p : N) (b : TreeN) (c : Child (r248Arity b))
    (n : TreeN) (x y : F) :
    let a := (r240Powers (ffFoilAdjacentCoord b) n).1*x
    let d := (r240Powers (ffFoilAdjacentCoord b) n).2*y
    (ffFoilCutEnergy p b c n (C p b c x y), ffFoilCutEnergy p b c n (C p b c x (-y))) =
      ((a + -d)*(a + -d), (a+d)*(a+d)) := by
  dsimp only
  unfold ffFoilCutEnergy
  rw [ff_foil_base_cut_iterate_read, ff_foil_base_cut_iterate_read]
  unfold r173RotationMul
  simp only [mul_neg, neg_neg]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_cut_residual_chart
#print axioms LocalStar.Rootless.ff_foil_cut_mirror_visible
#print axioms LocalStar.Rootless.ff_foil_cut_mirror_residual
#print axioms LocalStar.Rootless.ff_foil_cut_mirror_all_labeled_even
#print axioms LocalStar.Rootless.ff_foil_cut_mirror_labeled_energy
#print axioms LocalStar.Rootless.ff_foil_cut_coherent_recombine
#print axioms LocalStar.Rootless.ff_foil_cut_coherent_mirror_energy
