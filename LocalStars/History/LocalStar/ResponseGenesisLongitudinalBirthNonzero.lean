module

public import LocalStar.ResponseGenesisLongitudinalBirthCommutator

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23ai_wedge_center_new (A B : Child four → Bool)
    (n : Child four) (hn : A n = false) (hBn : B n = true) :
    wedge (sigR B) (sigR A) LV.center (LV.leaf n) =
      card (K := QStar) four A := by
  change -card (K := QStar) four B * ind (A n) +
      -(-card (K := QStar) four A * ind (B n)) =
        card (K := QStar) four A
  rw [hn, hBn, ind_false, ind_true,
    mul_zero, mul_one, neg_neg, zero_add]

theorem b23ai_comm_center_new (A B : Child four → Bool)
    (n old : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B =
      card (K := QStar) four A + 𝟙)
    (hn : A n = false) (hBn : B n = true) :
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
      LV.center (LV.leaf n) =
        (inv (card (K := QStar) four B) *
          inv (card (K := QStar) four B)) *
            card (K := QStar) four A := by
  calc
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
        LV.center (LV.leaf n) =
          (inv (card (K := QStar) four B) *
            inv (card (K := QStar) four B)) *
              wedge (sigR B) (sigR A) LV.center (LV.leaf n) :=
        b23ah_longitudinal_comm_entry A B old hAB hOld hCard
          LV.center (LV.leaf n)
    _ = (inv (card (K := QStar) four B) *
          inv (card (K := QStar) four B)) *
            card (K := QStar) four A :=
      congrArg (fun x : QStar =>
          (inv (card (K := QStar) four B) *
            inv (card (K := QStar) four B)) * x)
        (b23ai_wedge_center_new A B n hn hBn)

theorem b23ai_comm_center_new_ne_zero (A B : Child four → Bool)
    (n old : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B =
      card (K := QStar) four A + 𝟙)
    (hn : A n = false) (hBn : B n = true) :
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
      LV.center (LV.leaf n) ≠ 𝟘 := by
  rw [b23ai_comm_center_new A B n old hAB hOld hCard hn hBn]
  have hk : card (K := QStar) four A ≠ 𝟘 :=
    card_ne_zero (K := QStar) (A := A) (i := old) hOld
  have hl : card (K := QStar) four B ≠ 𝟘 :=
    card_ne_zero (K := QStar) (A := B) (i := n) hBn
  exact TField.mul_ne_zero'
    (TField.mul_ne_zero' (TOField.inv_ne_zero hl)
      (TOField.inv_ne_zero hl)) hk

theorem b23ai_longitudinal_comm_nonzero (A B : Child four → Bool)
    (n old : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B =
      card (K := QStar) four A + 𝟙)
    (hn : A n = false) (hBn : B n = true) :
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A) ≠
      (opZero : Op four) := by
  intro hZero
  have hEntry := congrArg
    (fun X : Op four => X LV.center (LV.leaf n)) hZero
  change comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
    LV.center (LV.leaf n) = (𝟘 : QStar) at hEntry
  exact (b23ai_comm_center_new_ne_zero A B n old
    hAB hOld hCard hn hBn) hEntry

theorem b23ai_transverse_comm_zero (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true) :
    comm (respP B) (respP A) = (opZero : Op four) := by
  funext u
  funext v
  change opMul (respP B) (respP A) u v +
    -opMul (respP A) (respP B) u v = (𝟘 : QStar)
  rw [opMul_respP_subset hAB,
    b23af_old_new_product A B hAB u v, add_neg_cancel]

theorem b23ai_birth_contrast (A B : Child four → Bool)
    (n old : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B =
      card (K := QStar) four A + 𝟙)
    (hn : A n = false) (hBn : B n = true) :
    comm (respP B) (respP A) = (opZero : Op four) ∧
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A) ≠
      (opZero : Op four) := by
  exact ⟨b23ai_transverse_comm_zero A B hAB,
    b23ai_longitudinal_comm_nonzero A B n old
      hAB hOld hCard hn hBn⟩

theorem b23ai_birth_contrast_stage12 :
    comm (respP b15Stage2) (respP b15Stage1) = (opZero : Op four) ∧
    comm (b23aaStageQCandidate b15Stage2)
      (b23aaStageQCandidate b15Stage1) ≠ (opZero : Op four) := by
  exact b23ai_birth_contrast b15Stage1 b15Stage2 q2 q1
    b23x_stage12_subset rfl b23y_stage12_count rfl rfl

theorem b23ai_birth_contrast_stage23 :
    comm (respP b15Stage3) (respP b15Stage2) = (opZero : Op four) ∧
    comm (b23aaStageQCandidate b15Stage3)
      (b23aaStageQCandidate b15Stage2) ≠ (opZero : Op four) := by
  exact b23ai_birth_contrast b15Stage2 b15Stage3 q3 q1
    b23x_stage23_subset rfl b23y_stage23_count rfl rfl

theorem b23ai_birth_contrast_stage34 :
    comm (respP b15Stage4) (respP b15Stage3) = (opZero : Op four) ∧
    comm (b23aaStageQCandidate b15Stage4)
      (b23aaStageQCandidate b15Stage3) ≠ (opZero : Op four) := by
  exact b23ai_birth_contrast b15Stage3 b15Stage4 q4 q1
    b15_stage3_subset rfl b23v_card_successor rfl rfl

end PLie
end LocalStar
