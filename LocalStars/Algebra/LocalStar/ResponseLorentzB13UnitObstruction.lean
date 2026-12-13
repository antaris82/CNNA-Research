module

public import LocalStar.ResponseLorentzB13OddProjection

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13u_mixed_doubleZero (i : Child four) :
    FullLie.DoubleZero (singletonMixed i) := by
  unfold singletonMixed mixPQ mixQP
  exact FullLie.doubleZero_add
    (FullLie.doubleZero_mul pFull_pCarrier.1
      (FullLie.doubleZero_mul (FullLie.respR_doubleZero (single i))
        Qfull_doubleZero))
    (FullLie.doubleZero_mul Qfull_doubleZero
      (FullLie.doubleZero_mul (FullLie.respR_doubleZero (single i))
        pFull_pCarrier.1))

theorem b13u_mixed_q1_ne_zero : singletonMixed q1 ≠ opZero := by
  intro hz
  apply b13_nonzero_comm_12
  funext u w
  change opMul (singletonMixed q1) (singletonMixed q2) u w +
    -opMul (singletonMixed q2) (singletonMixed q1) u w = 𝟘
  rw [hz, opMul_zero_left, opMul_zero_right]
  exact add_neg_cancel _

theorem b13u_unit_not_invariant :
    ¬ b12Invariant (FullLie.uDZ four) := by
  intro h
  have hK := b13u_mixed_doubleZero q1
  have hi := h q1
  rw [FullLie.mul_uDZ hK, FullLie.uDZ_mul hK] at hi
  have hk : singletonMixed q1 = opZero := by
    funext u w
    have he := congrFun (congrFun hi u) w
    change singletonMixed q1 u w + singletonMixed q1 u w =
      (𝟘 : QStar) at he
    apply b12d_two_cancel
    calc
      (𝟙 + 𝟙) * singletonMixed q1 u w =
          singletonMixed q1 u w + singletonMixed q1 u w := by
        rw [right_distrib, one_mul]
      _ = 𝟘 := he
      _ = (𝟙 + 𝟙) * (𝟘 : QStar) := by rw [mul_zero]
  exact b13u_mixed_q1_ne_zero hk

end PLie
end LocalStar
