module

public import LocalStar.ResponseGenesisEffectiveBirthStages
public import LocalStar.ResponseGenesisBirthInnovationProjection

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

def b23zProjectedInc (B : Child four → Bool) (n : Child four) : LV four → QStar :=
  fun u => respP B u (LV.leaf n)

def b23zStageLong (B : Child four → Bool) (n : Child four) : LV four → QStar :=
  fun u => incVec n u + -b23zProjectedInc B n u

def b23zStageMixed (B : Child four → Bool) (n : Child four) : Op four :=
  opAdd (outer (b23zProjectedInc B n) (b23zStageLong B n))
    (outer (b23zStageLong B n) (b23zProjectedInc B n))

theorem b23z_old_column_zero (A : Child four → Bool) (n : Child four)
    (hn : A n = false) (u : LV four) :
    respP A u (LV.leaf n) = 𝟘 := by
  cases u with
  | center => rfl
  | leaf i =>
    rw [respP_leaf_leaf, hn, ind_false, mul_zero, zero_mul]

theorem b23z_projected_birth_general
    (A B : Child four → Bool) (n old : Child four)
    (hB : ∀ i, B i = (A i || single n i))
    (hn : A n = false) (hOld : A old = true)
    (hCard : card (K := QStar) four B = card (K := QStar) four A + 𝟙)
    (u : LV four) :
    b23zProjectedInc B n u =
      b23yRate A B * b23yInnovation A n u := by
  have h := b23y_effective_general A B n old hB hn hOld hCard
    u (LV.leaf n)
  change respP B u (LV.leaf n) + -(respP A u (LV.leaf n)) =
      b23yRate A B *
        (b23yInnovation A n u * b23yInnovation A n (LV.leaf n)) at h
  rw [b23z_old_column_zero A n hn u, neg_zero, add_zero,
      b23y_new_innovation A n hn, mul_one] at h
  exact h

theorem b23z_long_center (B : Child four → Bool) (n : Child four) :
    b23zStageLong B n LV.center = -𝟙 := by
  change incVec n LV.center + -(respP B LV.center (LV.leaf n)) = -𝟙
  rw [incVec_center]
  change (-𝟙 : QStar) + -𝟘 = -𝟙
  rw [neg_zero, add_zero]

theorem b23z_long_leaf (B : Child four → Bool) (n i : Child four)
    (hBn : B n = true) :
    b23zStageLong B n (LV.leaf i) =
      ind (B i) * inv (card (K := QStar) four B) := by
  change incVec n (LV.leaf i) + -(respP B (LV.leaf i) (LV.leaf n)) = _
  rw [incVec_leaf, respP_leaf_leaf, hBn, ind_true, mul_one]
  cases hi : B i with
  | true =>
    rw [ind_true, one_mul, neg_add, neg_neg,
      ← add_assoc, add_neg_cancel, zero_add]
    exact (one_mul (inv (card (K := QStar) four B))).symm
  | false =>
    have hneq : i ≠ n := by
      intro e
      rw [e, hBn] at hi
      exact nomatch hi
    rw [ind_false, zero_mul, neg_zero,
      delta_ne (𝟙 : QStar) hneq, add_zero]
    exact (zero_mul (inv (card (K := QStar) four B))).symm

theorem b23z_mixed_general
    (A B : Child four → Bool) (n old : Child four)
    (hB : ∀ i, B i = (A i || single n i))
    (hn : A n = false) (hOld : A old = true)
    (hCard : card (K := QStar) four B = card (K := QStar) four A + 𝟙)
    (u w : LV four) :
    b23zStageMixed B n u w =
      b23yRate A B *
        (b23yInnovation A n u * b23zStageLong B n w +
          b23zStageLong B n u * b23yInnovation A n w) := by
  change b23zProjectedInc B n u * b23zStageLong B n w +
      b23zStageLong B n u * b23zProjectedInc B n w = _
  rw [b23z_projected_birth_general A B n old hB hn hOld hCard u,
    b23z_projected_birth_general A B n old hB hn hOld hCard w]
  exact polyCheck_sound
    (lookup [b23yRate A B, b23yInnovation A n u,
      b23zStageLong B n w, b23zStageLong B n u,
      b23yInnovation A n w]) b23w_mixed_cert

theorem b23z_stage12_mixed (u w : LV four) :
    b23zStageMixed b15Stage2 q2 u w =
      b23yRate b15Stage1 b15Stage2 *
        (b23yInnovation b15Stage1 q2 u * b23zStageLong b15Stage2 q2 w +
          b23zStageLong b15Stage2 q2 u * b23yInnovation b15Stage1 q2 w) := by
  exact b23z_mixed_general b15Stage1 b15Stage2 q2 q1
    (fun _ => rfl) rfl rfl b23y_stage12_count u w

theorem b23z_stage23_mixed (u w : LV four) :
    b23zStageMixed b15Stage3 q3 u w =
      b23yRate b15Stage2 b15Stage3 *
        (b23yInnovation b15Stage2 q3 u * b23zStageLong b15Stage3 q3 w +
          b23zStageLong b15Stage3 q3 u * b23yInnovation b15Stage2 q3 w) := by
  exact b23z_mixed_general b15Stage2 b15Stage3 q3 q1
    (fun _ => rfl) rfl rfl b23y_stage23_count u w

theorem b23z_stage34_mixed (u w : LV four) :
    b23zStageMixed b15Stage4 q4 u w =
      b23yRate b15Stage3 b15Stage4 *
        (b23yInnovation b15Stage3 q4 u * b23zStageLong b15Stage4 q4 w +
          b23zStageLong b15Stage4 q4 u * b23yInnovation b15Stage3 q4 w) := by
  exact b23z_mixed_general b15Stage3 b15Stage4 q4 q1
    (fun _ => rfl) rfl rfl b23v_card_successor u w

end PLie
end LocalStar
