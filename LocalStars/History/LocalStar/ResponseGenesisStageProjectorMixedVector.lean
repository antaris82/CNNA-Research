module

public import LocalStar.ResponseGenesisStageLongitudinalIdempotence

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b23ad_R_incVec (B : Child four → Bool) (n : Child four)
    (hBn : B n = true) (u : LV four) :
    act (respR B) (incVec n) u = incVec n u + sigR B u := by
  rw [a3_act_incVec]
  cases u with
  | center =>
    change -ind (B n) + -(card (K := QStar) four B) =
      (-𝟙 : QStar) + -(card (K := QStar) four B)
    rw [hBn, ind_true]
  | leaf i =>
    rw [incVec_leaf n i]
    change ind (B i) * delta n (𝟙 : QStar) i + -(-ind (B i)) =
      delta n (𝟙 : QStar) i + ind (B i)
    have h : ind (B i) * delta n (𝟙 : QStar) i = delta n (𝟙 : QStar) i := by
      cases Child.decEq i n with
      | isTrue he =>
        subst i
        rw [delta_self, hBn, ind_true, one_mul]
      | isFalse he =>
        rw [delta_ne (𝟙 : QStar) he, mul_zero]
    rw [neg_neg, h]

theorem b23ad_sigma_long (B : Child four → Bool) (n : Child four)
    (hBn : B n = true) (u : LV four) :
    sigR B u = card (K := QStar) four B * b23zStageLong B n u := by
  cases u with
  | center =>
    change -(card (K := QStar) four B) =
      card (K := QStar) four B * b23zStageLong B n LV.center
    rw [b23z_long_center, mul_neg, mul_one]
  | leaf i =>
    change ind (B i) =
      card (K := QStar) four B * b23zStageLong B n (LV.leaf i)
    rw [b23z_long_leaf B n i hBn]
    exact (b23ac_card_indicator_cancel B i).symm

theorem b23ad_residual_cert :
    polyCheck
      ((vv i0 + vv i2 * (vv i0 + -vv i1)) + -vv i1)
      ((vv i2 + PE.one) * (vv i0 + -vv i1)) = true := by
  decide +kernel

theorem b23ad_Q_incVec (B : Child four → Bool) (n : Child four)
    (hBn : B n = true) (u : LV four) :
    act (b23aaStageQCandidate B) (incVec n) u =
      b23zStageLong B n u := by
  have hPoly := polyCheck_sound
    (lookup [incVec n u, act (respP B) (incVec n) u,
      card (K := QStar) four B]) b23ad_residual_cert
  change
    (incVec n u + card (K := QStar) four B *
      (incVec n u + -act (respP B) (incVec n) u)) +
      -act (respP B) (incVec n) u =
    (card (K := QStar) four B + 𝟙) *
      (incVec n u + -act (respP B) (incVec n) u) at hPoly
  calc
    act (b23aaStageQCandidate B) (incVec n) u =
        inv (card (K := QStar) four B + 𝟙) *
          (act (respR B) (incVec n) u +
            -act (respP B) (incVec n) u) := by
      change act
          (opSmul (inv (card (K := QStar) four B + 𝟙))
            (opSub (respR B) (respP B))) (incVec n) u = _
      rw [b22m_act_smul, b22l_act_sub]
    _ = inv (card (K := QStar) four B + 𝟙) *
          ((incVec n u + sigR B u) +
            -act (respP B) (incVec n) u) := by
      rw [b23ad_R_incVec B n hBn u]
    _ = inv (card (K := QStar) four B + 𝟙) *
          ((card (K := QStar) four B + 𝟙) * b23zStageLong B n u) := by
      rw [b23ad_sigma_long B n hBn u,
        b23aa_long_residual B n u]
      exact congrArg
        (fun x : QStar => inv (card (K := QStar) four B + 𝟙) * x) hPoly
    _ = b23zStageLong B n u := by
      rw [← mul_assoc,
        inv_mul_self (K := QStar) (card_succ_ne_zero B), one_mul]

end PLie
end LocalStar
