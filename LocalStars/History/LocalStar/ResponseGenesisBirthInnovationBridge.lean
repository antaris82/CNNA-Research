module

public import LocalStar.ResponseGenesisLastBirthExplicitSix
public import LocalStar.Schur

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23tOldLeafMean (i : Child four) : QStar :=
  ind (b15Stage3 i) * inv (card (K := QStar) four b15Stage3)

def b23tBirthInnovation : LV four → QStar
  | LV.center => 𝟘
  | LV.leaf i => ind (single q4 i) + -b23tOldLeafMean i

def b23tUpdateRate : QStar :=
  card (K := QStar) four b15Stage3 *
    inv (card (K := QStar) four b15Stage4)

theorem b23t_shared_birth_operator :
    b15LastTransition =
        opSmul b12gFour
          (wedge (a3ProjectedInc q4) b13c_longitudinal) ∧
    singletonMixed q4 =
        opAdd
          (outer (a3ProjectedInc q4) b13c_longitudinal)
          (outer b13c_longitudinal (a3ProjectedInc q4)) ∧
    opMul b15LastTransition b12RawForm =
        opSmul b12gFour (singletonMixed q4) := by
  refine ⟨?_, ?_, ?_⟩
  · funext u w
    exact b16_last_wedge_transverse u w
  · exact b22c_actual_mixed_outer q4
  · exact b17_last_transition_lorentz

theorem b23t_last_transition_coefficients :
    b22mActualSixSum b23LastBirthCoefficients =
      opMul b15LastTransition b12RawForm := by
  calc
    b22mActualSixSum b23LastBirthCoefficients =
        b22rCanonicalLastBirth ([] : Word (Child four)) :=
      b23_last_birth_explicit_six []
    _ = opMul b15LastTransition b12RawForm := by
      unfold b22rCanonicalLastBirth
      rw [b20_canonical_last_transition]

def b23tEffectiveUpdateGoal : Prop :=
  ∀ u w : LV four,
    opSub (respP b15Stage4) (respP b15Stage3) u w =
      b23tUpdateRate *
        (b23tBirthInnovation u * b23tBirthInnovation w)

def b23tHistoricalLeafGoal : Prop :=
  ∀ i j : Child four,
    b15LastTransition (LV.leaf i) (LV.leaf j) =
      card (K := QStar) four b15Stage3 *
        (b23tBirthInnovation (LV.leaf i) * b23tOldLeafMean j +
          -(b23tOldLeafMean i * b23tBirthInnovation (LV.leaf j)))

def b23tMixedInnovationGoal : Prop :=
  ∀ u w : LV four,
    singletonMixed q4 u w =
      b23tUpdateRate *
        (b23tBirthInnovation u * b13c_longitudinal w +
          b13c_longitudinal u * b23tBirthInnovation w)

end PLie
end LocalStar
