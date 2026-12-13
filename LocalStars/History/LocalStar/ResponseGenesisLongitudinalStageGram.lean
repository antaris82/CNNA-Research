module

public import LocalStar.ResponseGenesisLongitudinalWedgeProducts

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj7_subset_13 (i : Child four)
    (hi : b15Stage1 i = true) : b15Stage3 i = true := by
  exact b23x_stage23_subset i (b23x_stage12_subset i hi)

theorem b23aj7_subset_14 (i : Child four)
    (hi : b15Stage1 i = true) : b15Stage4 i = true := by
  exact b15_stage3_subset i
    (b23x_stage23_subset i (b23x_stage12_subset i hi))

theorem b23aj7_subset_24 (i : Child four)
    (hi : b15Stage2 i = true) : b15Stage4 i = true := by
  exact b15_stage3_subset i (b23x_stage23_subset i hi)

theorem b23aj7_pair_11 :
    pair (sigR b15Stage1) (sigR b15Stage1) =
      card (K := QStar) four b15Stage1 *
        (card (K := QStar) four b15Stage1 + 𝟙) := by
  exact b23ag_pair_nested b15Stage1 b15Stage1 (fun _ hi => hi)

theorem b23aj7_pair_12 :
    pair (sigR b15Stage1) (sigR b15Stage2) =
      card (K := QStar) four b15Stage1 *
        (card (K := QStar) four b15Stage2 + 𝟙) := by
  exact b23ag_pair_nested b15Stage1 b15Stage2 b23x_stage12_subset

theorem b23aj7_pair_13 :
    pair (sigR b15Stage1) (sigR b15Stage3) =
      card (K := QStar) four b15Stage1 *
        (card (K := QStar) four b15Stage3 + 𝟙) := by
  exact b23ag_pair_nested b15Stage1 b15Stage3 b23aj7_subset_13

theorem b23aj7_pair_14 :
    pair (sigR b15Stage1) (sigR b15Stage4) =
      card (K := QStar) four b15Stage1 *
        (card (K := QStar) four b15Stage4 + 𝟙) := by
  exact b23ag_pair_nested b15Stage1 b15Stage4 b23aj7_subset_14

theorem b23aj7_pair_22 :
    pair (sigR b15Stage2) (sigR b15Stage2) =
      card (K := QStar) four b15Stage2 *
        (card (K := QStar) four b15Stage2 + 𝟙) := by
  exact b23ag_pair_nested b15Stage2 b15Stage2 (fun _ hi => hi)

theorem b23aj7_pair_23 :
    pair (sigR b15Stage2) (sigR b15Stage3) =
      card (K := QStar) four b15Stage2 *
        (card (K := QStar) four b15Stage3 + 𝟙) := by
  exact b23ag_pair_nested b15Stage2 b15Stage3 b23x_stage23_subset

theorem b23aj7_pair_24 :
    pair (sigR b15Stage2) (sigR b15Stage4) =
      card (K := QStar) four b15Stage2 *
        (card (K := QStar) four b15Stage4 + 𝟙) := by
  exact b23ag_pair_nested b15Stage2 b15Stage4 b23aj7_subset_24

theorem b23aj7_pair_33 :
    pair (sigR b15Stage3) (sigR b15Stage3) =
      card (K := QStar) four b15Stage3 *
        (card (K := QStar) four b15Stage3 + 𝟙) := by
  exact b23ag_pair_nested b15Stage3 b15Stage3 (fun _ hi => hi)

theorem b23aj7_pair_34 :
    pair (sigR b15Stage3) (sigR b15Stage4) =
      card (K := QStar) four b15Stage3 *
        (card (K := QStar) four b15Stage4 + 𝟙) := by
  exact b23ag_pair_nested b15Stage3 b15Stage4 b15_stage3_subset

theorem b23aj7_pair_44 :
    pair (sigR b15Stage4) (sigR b15Stage4) =
      card (K := QStar) four b15Stage4 *
        (card (K := QStar) four b15Stage4 + 𝟙) := by
  exact b23ag_pair_nested b15Stage4 b15Stage4 (fun _ hi => hi)

end PLie
end LocalStar
