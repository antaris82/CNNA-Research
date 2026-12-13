module

public import LocalStar.ResponseLorentzFormCoordinates

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn


def b12dNineDiagonalEq (G : Op four) : Prop :=
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.leaf q1) (LV.leaf q1) = 𝟘 ∧
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.leaf q2) (LV.leaf q2) = 𝟘 ∧
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.leaf q3) (LV.leaf q3) = 𝟘 ∧
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.leaf q4) (LV.leaf q4) = 𝟘 ∧
  opAdd (opMul (singletonMixed q2) G) (opMul G (singletonMixed q2))
    (LV.leaf q1) (LV.leaf q1) = 𝟘 ∧
  opAdd (opMul (singletonMixed q2) G) (opMul G (singletonMixed q2))
    (LV.leaf q2) (LV.leaf q2) = 𝟘 ∧
  opAdd (opMul (singletonMixed q2) G) (opMul G (singletonMixed q2))
    (LV.leaf q3) (LV.leaf q3) = 𝟘 ∧
  opAdd (opMul (singletonMixed q3) G) (opMul G (singletonMixed q3))
    (LV.leaf q1) (LV.leaf q1) = 𝟘 ∧
  opAdd (opMul (singletonMixed q3) G) (opMul G (singletonMixed q3))
    (LV.leaf q3) (LV.leaf q3) = 𝟘

theorem b12dNineDiagonalEq_of_invariant (G : Op four)
    (h : b12Invariant G) : b12dNineDiagonalEq G := by
  have entry : ∀ i j : Child four,
      opAdd (opMul (singletonMixed i) G) (opMul G (singletonMixed i))
        (LV.leaf j) (LV.leaf j) = 𝟘 := by
    intro i j
    exact congrFun (congrFun (h i) (LV.leaf j)) (LV.leaf j)
  unfold b12dNineDiagonalEq
  exact ⟨entry q1 q1, entry q1 q2, entry q1 q3, entry q1 q4,
    entry q2 q1, entry q2 q2, entry q2 q3, entry q3 q1, entry q3 q3⟩


def b12dTwoP : PE := PE.one + PE.one
def b12dThreeP : PE := b12dTwoP + PE.one
def b12dSevenP : PE := (b12dThreeP + b12dTwoP) + b12dTwoP
def b12dTenP : PE := b12dSevenP + b12dThreeP

def b12dThree : QStar := (𝟙 + 𝟙) + 𝟙
def b12dSeven : QStar := (b12dThree + (𝟙 + 𝟙)) + (𝟙 + 𝟙)
def b12dTen : QStar := b12dSeven + b12dThree

theorem b12d_cert_diagonal :
    polyCheck
      (b12dTenP * vv i0 + b12dSevenP * (vv i1 + -(vv i0)))
      (b12dThreeP * vv i0 + b12dSevenP * vv i1) = true := by
  decide +kernel

theorem b12d_cert_offdiagonal :
    polyCheck
      (b12dTenP * vv i1 + -(b12dThreeP * (vv i1 + -(vv i0))))
      (b12dThreeP * vv i0 + b12dSevenP * vv i1) = true := by
  decide +kernel


theorem b12d_normalization_scaled (a b : QStar)
    (h : b12dThree * a + b12dSeven * b = 𝟘) :
    (b12dTen * a + b12dSeven * (b + -a) = 𝟘) ∧
    (b12dTen * b + -(b12dThree * (b + -a)) = 𝟘) := by
  have e1 := polyCheck_sound (lookup [a, b]) b12d_cert_diagonal
  have e2 := polyCheck_sound (lookup [a, b]) b12d_cert_offdiagonal
  change b12dTen * a + b12dSeven * (b + -a) =
    b12dThree * a + b12dSeven * b at e1
  change b12dTen * b + -(b12dThree * (b + -a)) =
    b12dThree * a + b12dSeven * b at e2
  rw [h] at e1 e2
  exact ⟨e1, e2⟩


theorem b12d_two_cancel {x y : QStar}
    (h : (𝟙 + 𝟙) * x = (𝟙 + 𝟙) * y) : x = y := by
  calc
    x = inv (𝟙 + 𝟙) * ((𝟙 + 𝟙) * x) :=
      (inv_mul_mul_self (K := QStar) two_ne_zero').symm
    _ = inv (𝟙 + 𝟙) * ((𝟙 + 𝟙) * y) := by rw [h]
    _ = y := inv_mul_mul_self (K := QStar) two_ne_zero'

theorem b12d_common_contraction {x y s : QStar}
    (hx : (𝟙 + 𝟙) * x = b12dThree * s)
    (hy : (𝟙 + 𝟙) * y = b12dThree * s) : x = y :=
  b12d_two_cancel (hx.trans hy.symm)

end PLie
end LocalStar
