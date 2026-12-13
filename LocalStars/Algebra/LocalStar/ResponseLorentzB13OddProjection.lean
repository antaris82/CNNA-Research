module

public import LocalStar.ResponseLorentzB13OddExtraction

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b13sOdd (X : Op four) : Op four :=
  opSub X (opMul (opMul b12RawForm X) b12RawForm)

theorem b13s_odd_unit_zero :
    b13sOdd (FullLie.uDZ four) = opZero := by
  unfold b13sOdd
  rw [FullLie.mul_uDZ b12RawForm_doubleZero, b13_rawForm_square]
  funext u w
  exact add_neg_cancel (FullLie.uDZ four u w)

theorem b13s_odd_rawForm_zero :
    b13sOdd b12RawForm = opZero := by
  unfold b13sOdd
  rw [b13_rawForm_square, FullLie.uDZ_mul b12RawForm_doubleZero]
  funext u w
  exact add_neg_cancel (b12RawForm u w)

theorem b13s_odd_mixed (i : Child four) :
    b13sOdd (singletonMixed i) =
      opAdd (singletonMixed i) (singletonMixed i) := by
  unfold b13sOdd
  rw [b13p_J_conjugate_K]
  funext u w
  change singletonMixed i u w + -((-𝟙) * singletonMixed i u w) =
    singletonMixed i u w + singletonMixed i u w
  rw [neg_mul, one_mul, neg_neg]

theorem b13s_odd_singleton (i : Child four) :
    b13sOdd (ri i) =
      opAdd (singletonMixed i) (singletonMixed i) :=
  b13o_response_odd_extraction i

end PLie
end LocalStar
