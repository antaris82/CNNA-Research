module

public import LocalStar.ResponseLorentzB13Core

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b13p_J_mul_K (i : Child four) :
    opMul b12RawForm (singletonMixed i) =
      opSub (mixQP i) (mixPQ i) := by
  funext u w
  change opMul (opSub Qfull Pfull) (singletonMixed i) u w =
    mixQP i u w + -mixPQ i u w
  rw [opMul_sub_left, b12_Q_mul_K, b12_P_mul_K]

theorem b13p_K_mul_J (i : Child four) :
    opMul (singletonMixed i) b12RawForm =
      opSub (mixPQ i) (mixQP i) := by
  funext u w
  change opMul (singletonMixed i) (opSub Qfull Pfull) u w =
    mixPQ i u w + -mixQP i u w
  rw [opMul_sub_right, b12_K_mul_Q, b12_K_mul_P]

theorem b13p_conjugate_cert :
    polyCheck
      ((-vv i0) + -vv i1)
      ((-PE.one) * (vv i1 + vv i0)) = true := by
  decide +kernel

theorem b13p_J_conjugate_K (i : Child four) :
    opMul (opMul b12RawForm (singletonMixed i)) b12RawForm =
      opSmul (-𝟙) (singletonMixed i) := by
  rw [b13p_J_mul_K]
  funext u w
  change opMul (opSub (mixQP i) (mixPQ i))
    (opSub Qfull Pfull) u w =
      (-𝟙) * (mixPQ i u w + mixQP i u w)
  rw [opMul_sub_left, opMul_sub_right, opMul_sub_right,
    b12_mixQP_mul_Q, b12_mixQP_mul_P,
    b12_mixPQ_mul_Q, b12_mixPQ_mul_P]
  change ((𝟘 : QStar) + -mixQP i u w) +
    -(mixPQ i u w + -(𝟘 : QStar)) = _
  rw [zero_add, neg_zero, add_zero]
  exact polyCheck_sound
    (lookup [mixQP i u w, mixPQ i u w]) b13p_conjugate_cert

end PLie
end LocalStar
