module

public import LocalStar.ResponseGenesisStageProjectorInterface

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23ab_RP (B : Child four → Bool) (u w : LV four) :
    opMul (respR B) (respP B) u w = respP B u w := by
  exact opMul_respR_respP_subset (A := B) (B := B)
    (fun _ hi => hi) u w

theorem b23ab_PR (B : Child four → Bool) (u w : LV four) :
    opMul (respP B) (respR B) u w = respP B u w := by
  calc
    opMul (respP B) (respR B) u w =
        opMul (respR B) (respP B) w u :=
      opMul_symm (respR_symm B) (respP_symm B) u w
    _ = respP B w u := b23ab_RP B w u
    _ = respP B u w := (respP_symm B u w).symm

theorem b23ab_PQ_zero (B : Child four → Bool) :
    opMul (respP B) (b23aaStageQCandidate B) = (opZero : Op four) := by
  funext u
  funext w
  change opMul (respP B)
    (opSmul (inv (card (K := QStar) four B + 𝟙))
      (opSub (respR B) (respP B))) u w = (𝟘 : QStar)
  calc
    opMul (respP B)
        (opSmul (inv (card (K := QStar) four B + 𝟙))
          (opSub (respR B) (respP B))) u w =
      inv (card (K := QStar) four B + 𝟙) *
        opMul (respP B) (opSub (respR B) (respP B)) u w := by
      rw [opMul_smul_right]
    _ = inv (card (K := QStar) four B + 𝟙) *
        (opMul (respP B) (respR B) u w +
          -opMul (respP B) (respP B) u w) := by
      rw [opMul_sub_right]
    _ = inv (card (K := QStar) four B + 𝟙) *
        (respP B u w + -respP B u w) := by
      rw [b23ab_PR B u w, b23aa_P_idempotent B]
    _ = 𝟘 := by
      rw [add_neg_cancel, mul_zero]

theorem b23ab_QP_zero (B : Child four → Bool) :
    opMul (b23aaStageQCandidate B) (respP B) = (opZero : Op four) := by
  funext u
  funext w
  change opMul
    (opSmul (inv (card (K := QStar) four B + 𝟙))
      (opSub (respR B) (respP B))) (respP B) u w = (𝟘 : QStar)
  calc
    opMul
        (opSmul (inv (card (K := QStar) four B + 𝟙))
          (opSub (respR B) (respP B))) (respP B) u w =
      inv (card (K := QStar) four B + 𝟙) *
        opMul (opSub (respR B) (respP B)) (respP B) u w := by
      rw [opMul_smul_left]
    _ = inv (card (K := QStar) four B + 𝟙) *
        (opMul (respR B) (respP B) u w +
          -opMul (respP B) (respP B) u w) := by
      rw [opMul_sub_left]
    _ = inv (card (K := QStar) four B + 𝟙) *
        (respP B u w + -respP B u w) := by
      rw [b23ab_RP B u w, b23aa_P_idempotent B]
    _ = 𝟘 := by
      rw [add_neg_cancel, mul_zero]

theorem b23ab_stage_cross_orthogonal (B : Child four → Bool) :
    opMul (respP B) (b23aaStageQCandidate B) = (opZero : Op four) ∧
    opMul (b23aaStageQCandidate B) (respP B) = (opZero : Op four) :=
  ⟨b23ab_PQ_zero B, b23ab_QP_zero B⟩

end PLie
end LocalStar
