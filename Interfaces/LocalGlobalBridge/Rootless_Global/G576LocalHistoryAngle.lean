import LocalStar.ResponseGenesisLongitudinalStageGram

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace Rootless

open PLie Zorn Origin

def r160StageAngle (A B : Child four → Bool) : QStar :=
  (inv (card (K := QStar) four B) * inv (card (K := QStar) four B)) *
    pair (sigR A) (sigR B)

theorem r160_scaledOuter_product (s t : QStar) (x y z w : LV four → QStar) :
    opMul (opSmul s (PLie.outer x y)) (opSmul t (PLie.outer z w)) =
      opSmul (s * (t * pair y z)) (PLie.outer x w) := by
  funext u v
  rw [opMul_smul_left, opMul_smul_right, opMul_outer]
  change s * (t * (pair y z * PLie.outer x w u v)) =
    (s * (t * pair y z)) * PLie.outer x w u v
  rw [mul_assoc s (t * pair y z) (PLie.outer x w u v),
    mul_assoc t (pair y z) (PLie.outer x w u v)]

theorem r160StageAngle_nested (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true) :
    r160StageAngle A B =
      (inv (card (K := QStar) four B) * inv (card (K := QStar) four B)) *
        (card (K := QStar) four A * (card (K := QStar) four B + 𝟙)) := by
  unfold r160StageAngle
  rw [b23ag_pair_nested A B hAB]

theorem r160StageAngle_compression (A B : Child four → Bool) (old : Child four)
    (hAB : ∀ i, A i = true → B i = true) (hOld : A old = true)
    (hCard : card (K := QStar) four B = card (K := QStar) four A + 𝟙) :
    opMul (opMul (b23aaStageQCandidate B) (b23aaStageQCandidate A))
      (b23aaStageQCandidate B) = opSmul (r160StageAngle A B) (b23aaStageQCandidate B) := by
  rw [b23ag_Q_outer B old (hAB old hOld), b23ag_Q_outer A old hOld,
    r160_scaledOuter_product, b23ah_birth_scalar A B old hAB hOld hCard,
    r160_scaledOuter_product]
  funext u v
  let m : QStar := card (K := QStar) four B
  let s : QStar := inv (m + 𝟙) * inv m
  let g : QStar := pair (sigR A) (sigR B)
  let x : QStar := PLie.outer (sigR B) (sigR B) u v
  change ((inv m * inv m) * (s * g)) * x = ((inv m * inv m) * g) * (s * x)
  rw [mul_comm s g, ← mul_assoc (inv m * inv m) g s, mul_assoc ((inv m * inv m) * g) s x]

theorem r160StageAngle_12 :
    r160StageAngle b15Stage1 b15Stage2 =
      (inv ((𝟙 + 𝟙) : QStar) * inv (𝟙 + 𝟙)) * ((𝟙 + 𝟙) + 𝟙) := by
  rw [r160StageAngle_nested _ _ b23x_stage12_subset, b23y_stage1_card,
    b23y_stage2_card, one_mul]

theorem r160StageAngle_23 :
    r160StageAngle b15Stage2 b15Stage3 =
      (inv (((𝟙 + 𝟙) + 𝟙) : QStar) * inv ((𝟙 + 𝟙) + 𝟙)) *
        ((𝟙 + 𝟙) * (((𝟙 + 𝟙) + 𝟙) + 𝟙)) := by
  rw [r160StageAngle_nested _ _ b23x_stage23_subset, b23y_stage2_card, b23u_stage3_card]

theorem r160StageAngle_34 :
    r160StageAngle b15Stage3 b15Stage4 =
      (inv ((((𝟙 + 𝟙) + 𝟙) + 𝟙) : QStar) * inv (((𝟙 + 𝟙) + 𝟙) + 𝟙)) *
        (((𝟙 + 𝟙) + 𝟙) * ((((𝟙 + 𝟙) + 𝟙) + 𝟙) + 𝟙)) := by
  rw [r160StageAngle_nested _ _ b15_stage3_subset, b23u_stage3_card, b23u_stage4_card]

theorem r160StageAngle_compression12 :
    opMul (opMul (b23aaStageQCandidate b15Stage2) (b23aaStageQCandidate b15Stage1))
      (b23aaStageQCandidate b15Stage2) =
      opSmul (r160StageAngle b15Stage1 b15Stage2) (b23aaStageQCandidate b15Stage2) :=
  r160StageAngle_compression _ _ q1 b23x_stage12_subset rfl b23y_stage12_count

theorem r160StageAngle_compression23 :
    opMul (opMul (b23aaStageQCandidate b15Stage3) (b23aaStageQCandidate b15Stage2))
      (b23aaStageQCandidate b15Stage3) =
      opSmul (r160StageAngle b15Stage2 b15Stage3) (b23aaStageQCandidate b15Stage3) :=
  r160StageAngle_compression _ _ q1 b23x_stage23_subset rfl b23y_stage23_count

theorem r160StageAngle_compression34 :
    opMul (opMul (b23aaStageQCandidate b15Stage4) (b23aaStageQCandidate b15Stage3))
      (b23aaStageQCandidate b15Stage4) =
      opSmul (r160StageAngle b15Stage3 b15Stage4) (b23aaStageQCandidate b15Stage4) :=
  r160StageAngle_compression _ _ q1 b15_stage3_subset rfl b23v_card_successor

end Rootless
end LocalStar
