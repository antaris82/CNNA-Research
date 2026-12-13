module

public import LocalStar.ResponseGenesisBirthHistoryStages

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23yInnovation (A : Child four → Bool) (n : Child four) : LV four → QStar
  | LV.center => 𝟘
  | LV.leaf i => b23xInnovation A n i

def b23yRate (A B : Child four → Bool) : QStar :=
  card (K := QStar) four A * inv (card (K := QStar) four B)

def b23yEffectiveGoal (A B : Child four → Bool) (n : Child four) : Prop :=
  ∀ u v : LV four,
    opSub (respP B) (respP A) u v =
      b23yRate A B * (b23yInnovation A n u * b23yInnovation A n v)

theorem b23y_old_not_new (A : Child four → Bool) (n i : Child four)
    (hn : A n = false) (hi : A i = true) : single n i = false := by
  cases h : single n i with
  | false => rfl
  | true =>
    have e : i = n := single_true h
    rw [e, hn] at hi
    exact nomatch hi

theorem b23y_old_innovation (A : Child four → Bool) (n i : Child four)
    (hn : A n = false) (hi : A i = true) :
    b23yInnovation A n (LV.leaf i) = -inv (card (K := QStar) four A) := by
  change ind (single n i) + -(ind (A i) * inv (card (K := QStar) four A)) = _
  rw [b23y_old_not_new A n i hn hi, hi, ind_false, ind_true, one_mul, zero_add]

theorem b23y_new_innovation (A : Child four → Bool) (n : Child four)
    (hn : A n = false) : b23yInnovation A n (LV.leaf n) = 𝟙 := by
  change ind (single n n) + -(ind (A n) * inv (card (K := QStar) four A)) = 𝟙
  rw [single_self, hn, ind_true, ind_false, zero_mul, neg_zero, add_zero]

theorem b23y_absent_innovation (A : Child four → Bool) (n i : Child four)
    (hi : A i = false) (hn : single n i = false) :
    b23yInnovation A n (LV.leaf i) = 𝟘 := by
  change ind (single n i) + -(ind (A i) * inv (card (K := QStar) four A)) = 𝟘
  rw [hi, hn, ind_false, zero_mul, neg_zero, zero_add]

theorem b23y_stage1_card :
    card (K := QStar) four b15Stage1 = 𝟙 := by
  rw [card_eq_sum, sum4]
  change (((𝟘 + 𝟙) + 𝟘) + 𝟘) + 𝟘 = (𝟙 : QStar)
  simp only [zero_add, add_zero]

theorem b23y_stage2_card :
    card (K := QStar) four b15Stage2 = 𝟙 + 𝟙 := by
  rw [card_eq_sum, sum4]
  change (((𝟘 + 𝟙) + 𝟙) + 𝟘) + 𝟘 = (𝟙 : QStar) + 𝟙
  simp only [zero_add, add_zero]

theorem b23y_stage12_count :
    card (K := QStar) four b15Stage2 =
      card (K := QStar) four b15Stage1 + 𝟙 := by
  rw [b23y_stage1_card, b23y_stage2_card]

theorem b23y_stage23_count :
    card (K := QStar) four b15Stage3 =
      card (K := QStar) four b15Stage2 + 𝟙 := by
  rw [b23u_stage3_card, b23y_stage2_card]

theorem b23y_effective_general
    (A B : Child four → Bool) (n old : Child four)
    (hB : ∀ i, B i = (A i || single n i))
    (hn : A n = false) (hOld : A old = true)
    (hCard : card (K := QStar) four B = card (K := QStar) four A + 𝟙) :
    b23yEffectiveGoal A B n := by
  let t : QStar := card (K := QStar) four A
  let a : QStar := inv t
  let b : QStar := inv (card (K := QStar) four B)
  have hBtrue (i : Child four) (hi : A i = true) : B i = true := by
    rw [hB i, hi]
    rfl
  have hNewTrue : B n = true := by
    rw [hB n, single_self]
    cases A n <;> rfl
  have ht : t * a = 𝟙 := by
    dsimp [t, a]
    exact mul_inv_self (card_ne_zero (K := QStar) (A := A) (i := old) hOld)
  have hb : (t + 𝟙) * b = 𝟙 := by
    dsimp [t, b]
    rw [← hCard]
    exact mul_inv_self (card_ne_zero (K := QStar) (A := B) (i := n) hNewTrue)
  have hs := b23v_three_scalar_identities t a b ht hb
  have hSym : IsSymm (opSub (respP B) (respP A)) :=
    opSub_symm (respP_symm B) (respP_symm A)
  have hOldOld (i j : Child four) (hi : A i = true) (hj : A j = true) :
      opSub (respP B) (respP A) (LV.leaf i) (LV.leaf j) =
        b23yRate A B * (b23yInnovation A n (LV.leaf i) * b23yInnovation A n (LV.leaf j)) := by
    unfold opSub
    rw [respP_leaf_leaf, respP_leaf_leaf]
    rw [hBtrue i hi, hBtrue j hj, hi, hj,
      b23y_old_innovation A n i hn hi, b23y_old_innovation A n j hn hj]
    simp only [ind_true, one_mul]
    change (delta j 𝟙 i + -b) + -(delta j 𝟙 i + -a) =
      (t * b) * (-a * -a)
    rw [b23v_sub_same, neg_mul_neg]
    exact hs.1
  have hOldNew (i : Child four) (hi : A i = true) :
      opSub (respP B) (respP A) (LV.leaf i) (LV.leaf n) =
        b23yRate A B * (b23yInnovation A n (LV.leaf i) * b23yInnovation A n (LV.leaf n)) := by
    have hine : i ≠ n := by
      intro e
      rw [e, hn] at hi
      exact nomatch hi
    unfold opSub
    rw [respP_leaf_leaf, respP_leaf_leaf]
    rw [hBtrue i hi, hNewTrue, hi, hn, delta_ne 𝟙 hine,
      b23y_old_innovation A n i hn hi, b23y_new_innovation A n hn]
    simp only [ind_true, ind_false, one_mul, mul_one, zero_mul,
      mul_zero, neg_zero, add_zero, zero_add]
    change -b = (t * b) * -a
    exact hs.2.1
  have hNewNew :
      opSub (respP B) (respP A) (LV.leaf n) (LV.leaf n) =
        b23yRate A B * (b23yInnovation A n (LV.leaf n) * b23yInnovation A n (LV.leaf n)) := by
    unfold opSub
    rw [respP_leaf_leaf, respP_leaf_leaf]
    rw [hNewTrue, hn, delta_self, b23y_new_innovation A n hn]
    simp only [ind_true, ind_false, one_mul, mul_one, zero_mul,
      mul_zero, neg_zero, add_zero]
    change 𝟙 + -b = t * b
    exact hs.2.2
  have hAbsentLeft (i j : Child four)
      (hi : A i = false) (hni : single n i = false) :
      opSub (respP B) (respP A) (LV.leaf i) (LV.leaf j) =
        b23yRate A B * (b23yInnovation A n (LV.leaf i) * b23yInnovation A n (LV.leaf j)) := by
    have hBi : B i = false := by rw [hB i, hi, hni]; rfl
    unfold opSub
    rw [respP_leaf_leaf, respP_leaf_leaf, hBi, hi,
      b23y_absent_innovation A n i hi hni]
    simp only [ind_false, zero_mul, mul_zero, neg_zero, zero_add]
  have hAbsentRight (i j : Child four)
      (hj : A j = false) (hnj : single n j = false) :
      opSub (respP B) (respP A) (LV.leaf i) (LV.leaf j) =
        b23yRate A B * (b23yInnovation A n (LV.leaf i) * b23yInnovation A n (LV.leaf j)) := by
    calc
      opSub (respP B) (respP A) (LV.leaf i) (LV.leaf j) =
          opSub (respP B) (respP A) (LV.leaf j) (LV.leaf i) :=
        hSym _ _
      _ = b23yRate A B *
          (b23yInnovation A n (LV.leaf j) * b23yInnovation A n (LV.leaf i)) :=
        hAbsentLeft j i hj hnj
      _ = _ := by
        rw [mul_comm (b23yInnovation A n (LV.leaf j))
          (b23yInnovation A n (LV.leaf i))]
  intro u v
  cases u with
  | center =>
    change (𝟘 : QStar) + -𝟘 = b23yRate A B * (𝟘 * b23yInnovation A n v)
    rw [neg_zero, zero_add, zero_mul, mul_zero]
  | leaf i =>
    cases v with
    | center =>
      calc
        opSub (respP B) (respP A) (LV.leaf i) LV.center =
            opSub (respP B) (respP A) LV.center (LV.leaf i) := hSym _ _
        _ = b23yRate A B * (𝟘 * b23yInnovation A n (LV.leaf i)) := by
          change (𝟘 : QStar) + -𝟘 = _
          rw [neg_zero, zero_add, zero_mul, mul_zero]
        _ = _ := by
          change b23yRate A B *
              ((𝟘 : QStar) * b23yInnovation A n (LV.leaf i)) =
            b23yRate A B *
              (b23yInnovation A n (LV.leaf i) * (𝟘 : QStar))
          exact congrArg (fun x : QStar => b23yRate A B * x)
            (mul_comm (𝟘 : QStar) (b23yInnovation A n (LV.leaf i)))
    | leaf j =>
      cases hi : A i with
      | true =>
        cases hj : A j with
        | true => exact hOldOld i j hi hj
        | false =>
          cases hnj : single n j with
          | false => exact hAbsentRight i j hj hnj
          | true =>
            have e : j = n := single_true hnj
            subst j
            exact hOldNew i hi
      | false =>
        cases hni : single n i with
        | false => exact hAbsentLeft i j hi hni
        | true =>
          have e : i = n := single_true hni
          subst i
          cases hj : A j with
          | true =>
            calc
              opSub (respP B) (respP A) (LV.leaf n) (LV.leaf j) =
                  opSub (respP B) (respP A) (LV.leaf j) (LV.leaf n) := hSym _ _
              _ = b23yRate A B *
                  (b23yInnovation A n (LV.leaf j) * b23yInnovation A n (LV.leaf n)) :=
                hOldNew j hj
              _ = _ := by
                rw [mul_comm (b23yInnovation A n (LV.leaf j))
                  (b23yInnovation A n (LV.leaf n))]
          | false =>
            cases hnj : single n j with
            | false => exact hAbsentRight n j hj hnj
            | true =>
              have e : j = n := single_true hnj
              subst j
              exact hNewNew

theorem b23y_effective_stage12 :
    b23yEffectiveGoal b15Stage1 b15Stage2 q2 := by
  exact b23y_effective_general b15Stage1 b15Stage2 q2 q1
    (fun i => rfl) rfl rfl b23y_stage12_count

theorem b23y_effective_stage23 :
    b23yEffectiveGoal b15Stage2 b15Stage3 q3 := by
  exact b23y_effective_general b15Stage2 b15Stage3 q3 q1
    (fun i => rfl) rfl rfl b23y_stage23_count

end PLie
end LocalStar
