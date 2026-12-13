import Rootless_Global.G251TwoContextProjectionAlgebra

open CSR CRing TField TOField

namespace LocalStar
namespace Rootless

def omegaTwoContextCoordinateEnergy (x : QStar × QStar) : QStar :=
  x.1 * x.1 + x.2 * x.2

def omegaTwoContextReverseQuarterTurn (x : QStar × QStar) : QStar × QStar :=
  (-x.2, x.1)

theorem omegaTwoContextCoordinateEnergy_nonneg (x : QStar × QStar) :
    (𝟘 : QStar) ≤ omegaTwoContextCoordinateEnergy x := by
  have h := add_le_add (mul_self_nonneg x.1) (mul_self_nonneg x.2)
  rw [zero_add] at h
  exact h

theorem omegaTwoContextQuarterTurn_energy (x : QStar × QStar) :
    omegaTwoContextCoordinateEnergy (omegaTwoContextComplexCandidate x) =
      omegaTwoContextCoordinateEnergy x := by
  rw [omegaTwoContextComplexCandidate_formula]
  change x.2 * x.2 + (-x.1) * (-x.1) = x.1 * x.1 + x.2 * x.2
  rw [neg_mul_neg, add_comm]

theorem omegaTwoContextReverseQuarterTurn_left (x : QStar × QStar) :
    omegaTwoContextReverseQuarterTurn (omegaTwoContextComplexCandidate x) = x := by
  rw [omegaTwoContextComplexCandidate_formula]
  change (-(-x.1), x.2) = x
  rw [neg_neg]

theorem omegaTwoContextReverseQuarterTurn_right (x : QStar × QStar) :
    omegaTwoContextComplexCandidate (omegaTwoContextReverseQuarterTurn x) = x := by
  rw [omegaTwoContextComplexCandidate_formula]
  change (x.1, -(-x.2)) = x
  rw [neg_neg]

theorem omegaTwoContextQuarterTurn_bijective :
    Function.Injective omegaTwoContextComplexCandidate ∧
      Function.Surjective omegaTwoContextComplexCandidate := by
  constructor
  · intro x y h
    have hh := congrArg omegaTwoContextReverseQuarterTurn h
    rw [omegaTwoContextReverseQuarterTurn_left, omegaTwoContextReverseQuarterTurn_left] at hh
    exact hh
  · intro x
    exact ⟨omegaTwoContextReverseQuarterTurn x, omegaTwoContextReverseQuarterTurn_right x⟩

theorem omegaTwoContextEnergy_not_unique_reversible_transition :
    ∃ f g : (QStar × QStar) → (QStar × QStar),
      (∀ x, omegaTwoContextCoordinateEnergy (f x) = omegaTwoContextCoordinateEnergy x) ∧
      (∀ x, omegaTwoContextCoordinateEnergy (g x) = omegaTwoContextCoordinateEnergy x) ∧
      (Function.Injective f ∧ Function.Surjective f) ∧
      (Function.Injective g ∧ Function.Surjective g) ∧ f ≠ g := by
  refine ⟨id, omegaTwoContextComplexCandidate, ?_, omegaTwoContextQuarterTurn_energy,
    ?_, omegaTwoContextQuarterTurn_bijective, ?_⟩
  · intro x
    rfl
  · exact ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
  · intro h
    have hh := congrArg (fun f : (QStar × QStar) → (QStar × QStar) => f (𝟙, 𝟘)) h
    change ((𝟙 : QStar), 𝟘) = omegaTwoContextComplexCandidate (𝟙, 𝟘) at hh
    rw [omegaTwoContextComplexCandidate_formula] at hh
    have hzero : (𝟙 : QStar) = 𝟘 := congrArg Prod.fst hh
    exact TOField.ne_of_lt (zero_lt_one : (𝟘 : QStar) < 𝟙) hzero.symm

end Rootless
end LocalStar
