module

public import LocalStar.ResponseGenesisStageProjectorOrthogonality

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b23ac_card_indicator_cancel (B : Child four → Bool) (i : Child four) :
    card (K := QStar) four B *
      (ind (B i) * inv (card (K := QStar) four B)) = ind (B i) := by
  cases hi : B i with
  | false =>
    rw [ind_false, zero_mul, mul_zero]
  | true =>
    rw [ind_true, one_mul]
    exact mul_inv_self (K := QStar) (card_ne_zero (K := QStar) hi)

theorem b23ac_ind_delta (B : Child four → Bool) (i j : Child four) :
    ind (B i) * delta j (𝟙 : QStar) i =
      ind (B i) * ind (B j) * delta j (𝟙 : QStar) i := by
  cases Child.decEq i j with
  | isTrue h =>
    subst j
    rw [delta_self, mul_one, mul_one, ind_mul_self]
  | isFalse h =>
    rw [delta_ne (𝟙 : QStar) h, mul_zero, mul_zero]

theorem b23ac_leaf_cert :
    polyCheck
      (vv i0 * ((vv i1 * vv i2) * vv i3 +
        -((vv i1 * vv i2) * (vv i3 + -(vv i4)))))
      ((vv i0 * (vv i1 * vv i4)) * vv i2) = true := by
  decide +kernel

theorem b23ac_sigma_outer (B : Child four → Bool) (u v : LV four) :
    sigR B u * sigR B v =
      card (K := QStar) four B *
        opSub (respR B) (respP B) u v := by
  cases u with
  | center =>
    cases v with
    | center =>
      change (-card (K := QStar) four B) * (-card (K := QStar) four B) =
        card (K := QStar) four B *
          (card (K := QStar) four B + -(𝟘 : QStar))
      rw [neg_mul_neg, neg_zero, add_zero]
    | leaf j =>
      change (-card (K := QStar) four B) * ind (B j) =
        card (K := QStar) four B *
          (-ind (B j) + -(𝟘 : QStar))
      rw [neg_zero, add_zero, mul_neg, neg_mul]
  | leaf i =>
    cases v with
    | center =>
      change ind (B i) * (-card (K := QStar) four B) =
        card (K := QStar) four B *
          (-ind (B i) + -(𝟘 : QStar))
      rw [neg_zero, add_zero, mul_neg, mul_neg, mul_comm]
    | leaf j =>
      change ind (B i) * ind (B j) =
        card (K := QStar) four B *
          (ind (B i) * delta j (𝟙 : QStar) i +
            -(ind (B i) * ind (B j) *
              (delta j (𝟙 : QStar) i +
                -inv (card (K := QStar) four B))))
      rw [b23ac_ind_delta B i j]
      have h := polyCheck_sound
        (lookup [card (K := QStar) four B,
          ind (B i), ind (B j), delta j (𝟙 : QStar) i,
          inv (card (K := QStar) four B)]) b23ac_leaf_cert
      change card (K := QStar) four B *
          (ind (B i) * ind (B j) * delta j (𝟙 : QStar) i +
            -(ind (B i) * ind (B j) *
              (delta j (𝟙 : QStar) i +
                -inv (card (K := QStar) four B)))) =
        (card (K := QStar) four B *
          (ind (B i) * inv (card (K := QStar) four B))) * ind (B j) at h
      rw [b23ac_card_indicator_cancel B i] at h
      exact h.symm

theorem b23ac_square_cert :
    polyCheck
      (((vv i0 + vv i2 * (vv i0 + -(vv i1))) + -(vv i1)) +
        -(vv i1 + -(vv i1)))
      ((vv i2 + PE.one) * (vv i0 + -(vv i1))) = true := by
  decide +kernel

theorem b23ac_difference_square (B : Child four → Bool) (u v : LV four) :
    opMul (opSub (respR B) (respP B))
        (opSub (respR B) (respP B)) u v =
      (card (K := QStar) four B + 𝟙) *
        opSub (respR B) (respP B) u v := by
  have hs : (fun i : Child four => B i && B i) = B := by
    funext i
    cases B i <;> rfl
  have hr := opMul_respR_respR B B u v
  rw [hs] at hr
  change opMul (respR B) (respR B) u v =
      respR B u v + sigR B u * sigR B v at hr
  change opMul (opSub (respR B) (respP B))
      (opSub (respR B) (respP B)) u v =
    (card (K := QStar) four B + 𝟙) *
      (respR B u v + -respP B u v)
  calc
    opMul (opSub (respR B) (respP B))
        (opSub (respR B) (respP B)) u v =
      (opMul (respR B) (respR B) u v +
        -opMul (respR B) (respP B) u v) +
        -(opMul (respP B) (respR B) u v +
          -opMul (respP B) (respP B) u v) := by
      rw [opMul_sub_left, opMul_sub_right, opMul_sub_right]
    _ = (respR B u v + sigR B u * sigR B v + -respP B u v) +
        -(respP B u v + -respP B u v) := by
      rw [hr, b23ab_RP B u v, b23ab_PR B u v,
        b23aa_P_idempotent B]
    _ = (card (K := QStar) four B + 𝟙) *
          (respR B u v + -respP B u v) := by
      rw [b23ac_sigma_outer B u v]
      have h := polyCheck_sound
        (lookup [respR B u v, respP B u v,
          card (K := QStar) four B]) b23ac_square_cert
      change (respR B u v +
          card (K := QStar) four B *
            (respR B u v + -respP B u v) + -respP B u v) +
          -(respP B u v + -respP B u v) =
        (card (K := QStar) four B + 𝟙) *
          (respR B u v + -respP B u v) at h
      exact h

theorem b23ac_Q_idempotent (B : Child four → Bool) :
    opMul (b23aaStageQCandidate B) (b23aaStageQCandidate B) =
      b23aaStageQCandidate B := by
  funext u
  funext v
  change opMul
      (opSmul (inv (card (K := QStar) four B + 𝟙))
        (opSub (respR B) (respP B)))
      (opSmul (inv (card (K := QStar) four B + 𝟙))
        (opSub (respR B) (respP B))) u v =
    inv (card (K := QStar) four B + 𝟙) *
      (respR B u v + -respP B u v)
  calc
    opMul
        (opSmul (inv (card (K := QStar) four B + 𝟙))
          (opSub (respR B) (respP B)))
        (opSmul (inv (card (K := QStar) four B + 𝟙))
          (opSub (respR B) (respP B))) u v =
      inv (card (K := QStar) four B + 𝟙) *
        (inv (card (K := QStar) four B + 𝟙) *
          opMul (opSub (respR B) (respP B))
            (opSub (respR B) (respP B)) u v) := by
      rw [opMul_smul_left, opMul_smul_right]
    _ = inv (card (K := QStar) four B + 𝟙) *
          (inv (card (K := QStar) four B + 𝟙) *
            ((card (K := QStar) four B + 𝟙) *
              (respR B u v + -respP B u v))) := by
      change inv (card (K := QStar) four B + 𝟙) *
          (inv (card (K := QStar) four B + 𝟙) *
            opMul (opSub (respR B) (respP B))
              (opSub (respR B) (respP B)) u v) =
        inv (card (K := QStar) four B + 𝟙) *
          (inv (card (K := QStar) four B + 𝟙) *
            ((card (K := QStar) four B + 𝟙) *
              opSub (respR B) (respP B) u v))
      exact congrArg
        (fun x : QStar =>
          inv (card (K := QStar) four B + 𝟙) *
            (inv (card (K := QStar) four B + 𝟙) * x))
        (b23ac_difference_square B u v)
    _ = inv (card (K := QStar) four B + 𝟙) *
        (respR B u v + -respP B u v) := by
      rw [← mul_assoc (inv (card (K := QStar) four B + 𝟙))
        (card (K := QStar) four B + 𝟙)
        (respR B u v + -respP B u v),
        inv_mul_self (K := QStar) (card_succ_ne_zero B), one_mul]

theorem b23ac_stage_orthogonality : b23aaStageOrthogonalityGoal := by
  intro B
  exact ⟨b23ac_Q_idempotent B, b23ab_PQ_zero B, b23ab_QP_zero B⟩

end PLie
end LocalStar
