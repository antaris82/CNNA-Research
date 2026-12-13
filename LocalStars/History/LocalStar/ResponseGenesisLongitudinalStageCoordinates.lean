module

public import LocalStar.ResponseGenesisLongitudinalStageGram

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj8_stage1_leaf :
    sigR b15Stage1 (LV.leaf q1) = (𝟙 : QStar) ∧
    sigR b15Stage1 (LV.leaf q2) = (𝟘 : QStar) ∧
    sigR b15Stage1 (LV.leaf q3) = (𝟘 : QStar) ∧
    sigR b15Stage1 (LV.leaf q4) = (𝟘 : QStar) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem b23aj8_stage2_leaf :
    sigR b15Stage2 (LV.leaf q1) = (𝟙 : QStar) ∧
    sigR b15Stage2 (LV.leaf q2) = (𝟙 : QStar) ∧
    sigR b15Stage2 (LV.leaf q3) = (𝟘 : QStar) ∧
    sigR b15Stage2 (LV.leaf q4) = (𝟘 : QStar) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem b23aj8_stage3_leaf :
    sigR b15Stage3 (LV.leaf q1) = (𝟙 : QStar) ∧
    sigR b15Stage3 (LV.leaf q2) = (𝟙 : QStar) ∧
    sigR b15Stage3 (LV.leaf q3) = (𝟙 : QStar) ∧
    sigR b15Stage3 (LV.leaf q4) = (𝟘 : QStar) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem b23aj8_stage4_leaf :
    sigR b15Stage4 (LV.leaf q1) = (𝟙 : QStar) ∧
    sigR b15Stage4 (LV.leaf q2) = (𝟙 : QStar) ∧
    sigR b15Stage4 (LV.leaf q3) = (𝟙 : QStar) ∧
    sigR b15Stage4 (LV.leaf q4) = (𝟙 : QStar) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem b23aj8_stage1_center :
    sigR b15Stage1 LV.center = -(𝟙 : QStar) := by
  change -(card (K := QStar) four b15Stage1) = -(𝟙 : QStar)
  rw [b23y_stage1_card]

theorem b23aj8_stage2_center :
    sigR b15Stage2 LV.center = -((𝟙 + 𝟙) : QStar) := by
  change -(card (K := QStar) four b15Stage2) = -((𝟙 + 𝟙) : QStar)
  rw [b23y_stage2_card]

theorem b23aj8_stage3_center :
    sigR b15Stage3 LV.center = -(((𝟙 + 𝟙) + 𝟙) : QStar) := by
  change -(card (K := QStar) four b15Stage3) = -(((𝟙 + 𝟙) + 𝟙) : QStar)
  rw [b23u_stage3_card]

theorem b23aj8_stage4_center :
    sigR b15Stage4 LV.center = -((((𝟙 + 𝟙) + 𝟙) + 𝟙) : QStar) := by
  change -(card (K := QStar) four b15Stage4) = -((((𝟙 + 𝟙) + 𝟙) + 𝟙) : QStar)
  rw [b23u_stage4_card]

end PLie
end LocalStar
