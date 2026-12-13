module

public import LocalStar.ResponseGenesisBirthInnovationBridge

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23u_stage3_card :
    card (K := QStar) four b15Stage3 = (𝟙 + 𝟙) + 𝟙 := by
  rw [card_eq_sum, sum4]
  change (((𝟘 + 𝟙) + 𝟙) + 𝟙) + 𝟘 = (𝟙 + 𝟙) + 𝟙
  rw [zero_add, add_zero]

theorem b23u_stage4_card :
    card (K := QStar) four b15Stage4 = ((𝟙 + 𝟙) + 𝟙) + 𝟙 := by
  rw [card_eq_sum, sum4]
  change (((𝟘 + 𝟙) + 𝟙) + 𝟙) + 𝟙 = ((𝟙 + 𝟙) + 𝟙) + 𝟙
  rw [zero_add]

theorem b23u_old_mean_new_zero : b23tOldLeafMean q4 = 𝟘 := by
  change (𝟘 : QStar) * inv (card (K := QStar) four b15Stage3) = 𝟘
  exact zero_mul _

theorem b23u_birth_new_unit : b23tBirthInnovation (LV.leaf q4) = 𝟙 := by
  change (𝟙 : QStar) + -b23tOldLeafMean q4 = 𝟙
  rw [b23u_old_mean_new_zero, neg_zero, add_zero]

theorem b23u_effective_symm :
    IsSymm (opSub (respP b15Stage4) (respP b15Stage3)) :=
  opSub_symm (respP_symm b15Stage4) (respP_symm b15Stage3)

theorem b23u_update_center_left (w : LV four) :
    opSub (respP b15Stage4) (respP b15Stage3) LV.center w =
      b23tUpdateRate *
        (b23tBirthInnovation LV.center * b23tBirthInnovation w) := by
  change (𝟘 : QStar) + -𝟘 =
    b23tUpdateRate * (𝟘 * b23tBirthInnovation w)
  rw [neg_zero, zero_add, zero_mul, mul_zero]

theorem b23u_update_center_right (u : LV four) :
    opSub (respP b15Stage4) (respP b15Stage3) u LV.center =
      b23tUpdateRate *
        (b23tBirthInnovation u * b23tBirthInnovation LV.center) := by
  calc
    opSub (respP b15Stage4) (respP b15Stage3) u LV.center =
        opSub (respP b15Stage4) (respP b15Stage3) LV.center u :=
      b23u_effective_symm u LV.center
    _ = b23tUpdateRate *
          (b23tBirthInnovation LV.center * b23tBirthInnovation u) :=
      b23u_update_center_left u
    _ = b23tUpdateRate *
          (b23tBirthInnovation u * b23tBirthInnovation LV.center) := by
      rw [mul_comm (b23tBirthInnovation LV.center)
                   (b23tBirthInnovation u)]

theorem b23u_effective_iff_leaf :
    b23tEffectiveUpdateGoal ↔
      ∀ i j : Child four,
        opSub (respP b15Stage4) (respP b15Stage3)
            (LV.leaf i) (LV.leaf j) =
          b23tUpdateRate *
            (b23tBirthInnovation (LV.leaf i) *
              b23tBirthInnovation (LV.leaf j)) := by
  constructor
  · intro h i j
    exact h (LV.leaf i) (LV.leaf j)
  · intro h u w
    cases u with
    | center => exact b23u_update_center_left w
    | leaf i =>
      cases w with
      | center => exact b23u_update_center_right (LV.leaf i)
      | leaf j => exact h i j

end PLie
end LocalStar
