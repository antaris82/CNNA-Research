module

public import LocalStar.ResponseGenesisActualBirthTriplet

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23af_old_new_product (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true) (u v : LV four) :
    opMul (respP A) (respP B) u v = respP A u v := by
  calc
    opMul (respP A) (respP B) u v =
        opMul (respP B) (respP A) v u :=
      opMul_symm (respP_symm B) (respP_symm A) u v
    _ = respP A v u := opMul_respP_subset hAB v u
    _ = respP A u v := (respP_symm A u v).symm

theorem b23af_increment_square (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true) :
    opMul (opSub (respP B) (respP A))
      (opSub (respP B) (respP A)) =
        opSub (respP B) (respP A) := by
  funext u
  funext v
  change opMul (opSub (respP B) (respP A))
      (opSub (respP B) (respP A)) u v =
        respP B u v + -respP A u v
  calc
    opMul (opSub (respP B) (respP A))
        (opSub (respP B) (respP A)) u v =
      (opMul (respP B) (respP B) u v +
        -opMul (respP B) (respP A) u v) +
      -(opMul (respP A) (respP B) u v +
        -opMul (respP A) (respP A) u v) := by
      rw [opMul_sub_left, opMul_sub_right, opMul_sub_right]
    _ = (respP B u v + -respP A u v) +
        -(respP A u v + -respP A u v) := by
      rw [b23aa_P_idempotent B, b23af_old_new_product A B hAB u v,
        opMul_respP_subset hAB, b23aa_P_idempotent A]
    _ = respP B u v + -respP A u v := by
      rw [add_neg_cancel, neg_zero, add_zero]

theorem b23af_old_increment_zero (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true) :
    opMul (respP A) (opSub (respP B) (respP A)) =
      (opZero : Op four) := by
  funext u
  funext v
  change opMul (respP A) (opSub (respP B) (respP A)) u v =
    (𝟘 : QStar)
  rw [opMul_sub_right, b23af_old_new_product A B hAB u v,
    b23aa_P_idempotent A, add_neg_cancel]

theorem b23af_increment_old_zero (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true) :
    opMul (opSub (respP B) (respP A)) (respP A) =
      (opZero : Op four) := by
  funext u
  funext v
  change opMul (opSub (respP B) (respP A)) (respP A) u v =
    (𝟘 : QStar)
  rw [opMul_sub_left, opMul_respP_subset hAB,
    b23aa_P_idempotent A, add_neg_cancel]

def b23afTransverseBirthGoal (A B : Child four → Bool) : Prop :=
  opMul (opSub (respP B) (respP A))
      (opSub (respP B) (respP A)) = opSub (respP B) (respP A) ∧
  opMul (respP A) (opSub (respP B) (respP A)) = opZero ∧
  opMul (opSub (respP B) (respP A)) (respP A) = opZero

theorem b23af_transverse_nested (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true) :
    b23afTransverseBirthGoal A B := by
  exact ⟨b23af_increment_square A B hAB,
    b23af_old_increment_zero A B hAB,
    b23af_increment_old_zero A B hAB⟩

theorem b23af_transverse_stage12 :
    b23afTransverseBirthGoal b15Stage1 b15Stage2 := by
  exact b23af_transverse_nested _ _ b23x_stage12_subset

theorem b23af_transverse_stage23 :
    b23afTransverseBirthGoal b15Stage2 b15Stage3 := by
  exact b23af_transverse_nested _ _ b23x_stage23_subset

theorem b23af_transverse_stage34 :
    b23afTransverseBirthGoal b15Stage3 b15Stage4 := by
  exact b23af_transverse_nested _ _ b15_stage3_subset

end PLie
end LocalStar
