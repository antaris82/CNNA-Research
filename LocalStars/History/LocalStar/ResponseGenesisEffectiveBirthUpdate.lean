module

public import LocalStar.ResponseGenesisEffectiveUpdateReduction

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23vOldCount : QStar := card (K := QStar) four b15Stage3

def b23vOldInv : QStar := inv b23vOldCount

def b23vNewInv : QStar := inv (card (K := QStar) four b15Stage4)

theorem b23v_card_successor :
    card (K := QStar) four b15Stage4 = b23vOldCount + 𝟙 := by
  unfold b23vOldCount
  rw [b23u_stage3_card, b23u_stage4_card]

theorem b23v_old_cancel : b23vOldCount * b23vOldInv = 𝟙 := by
  unfold b23vOldInv b23vOldCount
  exact mul_inv_self (K := QStar)
    (card_ne_zero (K := QStar) (A := b15Stage3) (i := q1) rfl)

theorem b23v_new_cancel :
    (b23vOldCount + 𝟙) * b23vNewInv = 𝟙 := by
  rw [← b23v_card_successor]
  unfold b23vNewInv
  exact mul_inv_self (K := QStar)
    (card_ne_zero (K := QStar) (A := b15Stage4) (i := q4)
      (b15_stage4_full q4))

theorem b23v_three_scalar_identities (t a b : QStar)
    (hta : t * a = 𝟙) (htb : (t + 𝟙) * b = 𝟙) :
    (a + -b = (t * b) * (a * a)) ∧
    (-b = (t * b) * (-a)) ∧
    (𝟙 + -b = t * b) := by
  have htba : (t * b) * a = b := by
    calc
      (t * b) * a = (t * a) * b := by
        rw [mul_assoc, mul_comm b a, ← mul_assoc]
      _ = b := by rw [hta, one_mul]
  have ha : a = b + b * a := by
    calc
      a = ((t + 𝟙) * b) * a := by rw [htb, one_mul]
      _ = (t * b + 𝟙 * b) * a := by rw [right_distrib]
      _ = (t * b) * a + (𝟙 * b) * a := by rw [right_distrib]
      _ = b + b * a := by rw [htba, one_mul]
  have hab : a + -b = b * a := by
    calc
      a + -b = (b + b * a) + -b := by
        exact congrArg (fun x : QStar => x + -b) ha
      _ = b * a := by
        rw [add_comm b (b * a), add_assoc, add_neg_cancel, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · calc
      a + -b = b * a := hab
      _ = (t * b) * (a * a) := by rw [← mul_assoc (t * b) a a, htba]
  · calc
      -b = -((t * b) * a) := by rw [htba]
      _ = (t * b) * (-a) := by rw [mul_neg]
  · calc
      𝟙 + -b = ((t + 𝟙) * b) + -b := by rw [htb]
      _ = (t * b + b) + -b := by rw [right_distrib, one_mul]
      _ = t * b := by rw [add_assoc, add_neg_cancel, add_zero]

theorem b23v_scalars :
    (b23vOldInv + -b23vNewInv =
      (b23vOldCount * b23vNewInv) * (b23vOldInv * b23vOldInv)) ∧
    (-b23vNewInv =
      (b23vOldCount * b23vNewInv) * (-b23vOldInv)) ∧
    (𝟙 + -b23vNewInv = b23vOldCount * b23vNewInv) :=
  b23v_three_scalar_identities _ _ _ b23v_old_cancel b23v_new_cancel

theorem b23v_sub_same (d a b : QStar) :
    (d + -b) + -(d + -a) = a + -b := by
  rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, add_comm]

theorem b23v_old_innovation (i : Child four)
    (hi : b15Stage3 i = true) (hn : single q4 i = false) :
    b23tBirthInnovation (LV.leaf i) = -b23vOldInv := by
  change ind (single q4 i) + -b23tOldLeafMean i = -b23vOldInv
  unfold b23tOldLeafMean b23vOldInv b23vOldCount
  rw [hn, hi, ind_false, ind_true, one_mul, zero_add]

theorem b23v_rate : b23tUpdateRate = b23vOldCount * b23vNewInv := rfl

theorem b23v_leaf_old_old (i j : Child four)
    (hi : b15Stage3 i = true) (hj : b15Stage3 j = true)
    (hni : single q4 i = false) (hnj : single q4 j = false) :
    opSub (respP b15Stage4) (respP b15Stage3) (LV.leaf i) (LV.leaf j) =
      b23tUpdateRate *
        (b23tBirthInnovation (LV.leaf i) * b23tBirthInnovation (LV.leaf j)) := by
  unfold opSub
  rw [respP_leaf_leaf, respP_leaf_leaf]
  rw [b15_stage4_full i, b15_stage4_full j, hi, hj]
  rw [b23v_old_innovation i hi hni, b23v_old_innovation j hj hnj, b23v_rate]
  simp only [ind_true, one_mul]
  rw [b23v_sub_same, neg_mul_neg]
  exact b23v_scalars.1

theorem b23v_leaf_old_new (i : Child four)
    (hi : b15Stage3 i = true)
    (hni : single q4 i = false) (hine : i ≠ q4) :
    opSub (respP b15Stage4) (respP b15Stage3) (LV.leaf i) (LV.leaf q4) =
      b23tUpdateRate *
        (b23tBirthInnovation (LV.leaf i) * b23tBirthInnovation (LV.leaf q4)) := by
  unfold opSub
  rw [respP_leaf_leaf, respP_leaf_leaf]
  rw [b15_stage4_full i, b15_stage4_full q4, hi]
  have hfour : b15Stage3 q4 = false := rfl
  rw [hfour, delta_ne 𝟙 hine]
  rw [b23v_old_innovation i hi hni, b23u_birth_new_unit, b23v_rate]
  simp only [ind_true, ind_false, one_mul, mul_one, zero_mul,
    mul_zero, neg_zero, add_zero, zero_add]
  exact b23v_scalars.2.1

theorem b23v_leaf_new_new :
    opSub (respP b15Stage4) (respP b15Stage3) (LV.leaf q4) (LV.leaf q4) =
      b23tUpdateRate *
        (b23tBirthInnovation (LV.leaf q4) * b23tBirthInnovation (LV.leaf q4)) := by
  unfold opSub
  rw [respP_leaf_leaf, respP_leaf_leaf]
  rw [b15_stage4_full q4]
  have hfour : b15Stage3 q4 = false := rfl
  rw [hfour, delta_self, b23u_birth_new_unit, b23v_rate]
  simp only [ind_true, ind_false, one_mul, mul_one, zero_mul,
    mul_zero, neg_zero, add_zero]
  exact b23v_scalars.2.2

theorem b23v_leaf_new_old (j : Child four)
    (hj : b15Stage3 j = true)
    (hnj : single q4 j = false) (hjne : j ≠ q4) :
    opSub (respP b15Stage4) (respP b15Stage3) (LV.leaf q4) (LV.leaf j) =
      b23tUpdateRate *
        (b23tBirthInnovation (LV.leaf q4) * b23tBirthInnovation (LV.leaf j)) := by
  calc
    opSub (respP b15Stage4) (respP b15Stage3) (LV.leaf q4) (LV.leaf j) =
        opSub (respP b15Stage4) (respP b15Stage3) (LV.leaf j) (LV.leaf q4) :=
      b23u_effective_symm _ _
    _ = b23tUpdateRate *
        (b23tBirthInnovation (LV.leaf j) * b23tBirthInnovation (LV.leaf q4)) :=
      b23v_leaf_old_new j hj hnj hjne
    _ = b23tUpdateRate *
        (b23tBirthInnovation (LV.leaf q4) * b23tBirthInnovation (LV.leaf j)) := by
      rw [mul_comm (b23tBirthInnovation (LV.leaf j))
        (b23tBirthInnovation (LV.leaf q4))]

theorem b23v_leaf_update (i j : Child four) :
    opSub (respP b15Stage4) (respP b15Stage3) (LV.leaf i) (LV.leaf j) =
      b23tUpdateRate *
        (b23tBirthInnovation (LV.leaf i) * b23tBirthInnovation (LV.leaf j)) := by
  rcases four_cases i with hi | hi | hi | hi <;> subst i
  · rcases four_cases j with hj | hj | hj | hj <;> subst j
    · exact b23v_leaf_old_old q1 q1 rfl rfl rfl rfl
    · exact b23v_leaf_old_old q1 q2 rfl rfl rfl rfl
    · exact b23v_leaf_old_old q1 q3 rfl rfl rfl rfl
    · exact b23v_leaf_old_new q1 rfl rfl (by decide)
  · rcases four_cases j with hj | hj | hj | hj <;> subst j
    · exact b23v_leaf_old_old q2 q1 rfl rfl rfl rfl
    · exact b23v_leaf_old_old q2 q2 rfl rfl rfl rfl
    · exact b23v_leaf_old_old q2 q3 rfl rfl rfl rfl
    · exact b23v_leaf_old_new q2 rfl rfl (by decide)
  · rcases four_cases j with hj | hj | hj | hj <;> subst j
    · exact b23v_leaf_old_old q3 q1 rfl rfl rfl rfl
    · exact b23v_leaf_old_old q3 q2 rfl rfl rfl rfl
    · exact b23v_leaf_old_old q3 q3 rfl rfl rfl rfl
    · exact b23v_leaf_old_new q3 rfl rfl (by decide)
  · rcases four_cases j with hj | hj | hj | hj <;> subst j
    · exact b23v_leaf_new_old q1 rfl rfl (by decide)
    · exact b23v_leaf_new_old q2 rfl rfl (by decide)
    · exact b23v_leaf_new_old q3 rfl rfl (by decide)
    · exact b23v_leaf_new_new

theorem b23v_effective_update : b23tEffectiveUpdateGoal :=
  b23u_effective_iff_leaf.mpr b23v_leaf_update

end PLie
end LocalStar
