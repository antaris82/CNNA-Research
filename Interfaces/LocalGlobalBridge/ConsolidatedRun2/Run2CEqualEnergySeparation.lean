/-
Run2 · Claude: kernel candidate for the informal sharpening of finding B08-1.
Two potentials agree on every forward layer of v, both have exact primitive energy one,
and differ at the parent of v. Status: kandidat.
-/
import Rootless_Global.G235FullLayerNonuniqueExtension
import Rootless_Global.G347SelectedTraceCutObstruction

open CSR CRing TField TOField

namespace LocalStar.Rootless

/-- A primitive cut potential has exact primitive energy `(a - b)²`. -/
theorem run2C_cutPotential_exact_energy (v : OmegaNode TreeN.zero) (c : TreeN) (a b : QStar) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaPrimitiveCutPotential v c a b)
      ((a + -b) * (a + -b)) := by
  refine ⟨omegaPrimitiveCutPotential_energyBound v c a b, fun M hM => ?_⟩
  have h := omegaEnergyBound_edge TreeN.zero (omegaPrimitiveCutPotential v c a b) M hM (v, c)
  unfold omegaEdgeCost at h
  rw [omegaPrimitiveCutPotential_drop] at h
  exact h

theorem run2C_two_sub_one : ((𝟙 + 𝟙 : QStar) + -𝟙) * ((𝟙 + 𝟙 : QStar) + -𝟙) = 𝟙 := by
  rw [CSR.add_assoc, add_neg_cancel, CSR.add_zero, one_mul]

/-- B08-1, sharpened: the forward layers of `v` and the exact energy do not determine
the value at the parent of `v`. -/
theorem run2C_forwardLayers_equal_energy_separation (v : OmegaNode TreeN.zero) :
    ∃ U W : OmegaNode TreeN.zero → QStar,
      OmegaExactPrimitiveEnergy TreeN.zero U 𝟙 ∧
      OmegaExactPrimitiveEnergy TreeN.zero W 𝟙 ∧
      omegaFiniteGradient TreeN.zero U ∧ omegaFiniteGradient TreeN.zero W ∧
      (∀ (n : TreeN) (x : OmegaNode TreeN.zero),
        omegaFullForwardLayer v n x → U x = W x) ∧
      U (omegaParent TreeN.zero v) = 𝟘 ∧
      W (omegaParent TreeN.zero v) = 𝟙 + 𝟙 := by
  let P := omegaParent TreeN.zero v
  let c := omegaIncoming TreeN.zero v
  refine ⟨omegaPrimitiveCutPotential P c 𝟘 𝟙, omegaPrimitiveCutPotential P c (𝟙 + 𝟙) 𝟙,
    ?_, ?_, omegaPrimitiveCutPotential_finiteGradient P c _ _,
    omegaPrimitiveCutPotential_finiteGradient P c _ _, ?_,
    omegaPrimitiveCutPotential_trace_parent P c _ _,
    omegaPrimitiveCutPotential_trace_parent P c _ _⟩
  · have h := run2C_cutPotential_exact_energy P c 𝟘 𝟙
    rw [zero_add, neg_mul_neg, one_mul] at h
    exact h
  · have h := run2C_cutPotential_exact_energy P c (𝟙 + 𝟙) 𝟙
    rw [run2C_two_sub_one] at h
    exact h
  · intro n x hx
    have hin : OmegaInCone TreeN.zero (omegaStep TreeN.zero P c) x := by
      show OmegaInCone TreeN.zero (omegaStep TreeN.zero (omegaParent TreeN.zero v)
        (omegaIncoming TreeN.zero v)) x
      rw [omegaStep_parent]
      exact omegaFullForwardLayer_inside_cone v x n hx
    rw [omegaPrimitiveCutPotential_inside P c _ _ x hin,
      omegaPrimitiveCutPotential_inside P c _ _ x hin]

/-- The parent values really differ. -/
theorem run2C_zero_ne_two : (𝟘 : QStar) ≠ 𝟙 + 𝟙 := by
  intro h
  have h1 : (𝟘 : QStar) < 𝟙 + 𝟙 := by
    have := TOField.add_lt_add_left (𝟙 : QStar) (zero_lt_one : (𝟘 : QStar) < 𝟙)
    rw [CSR.add_zero] at this
    exact lt_trans zero_lt_one this
  rw [← h] at h1
  exact TOField.lt_irrefl _ h1

end LocalStar.Rootless

#print axioms LocalStar.Rootless.run2C_cutPotential_exact_energy
#print axioms LocalStar.Rootless.run2C_forwardLayers_equal_energy_separation
#print axioms LocalStar.Rootless.run2C_zero_ne_two
