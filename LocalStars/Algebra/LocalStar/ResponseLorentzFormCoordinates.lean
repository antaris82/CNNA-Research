module

public import LocalStar.ResponseLorentzFormExistence

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b12bNormalization (G : Op four) : QStar :=
  G (LV.leaf q1) (LV.leaf q2) + -G (LV.leaf q1) (LV.leaf q1)

def b12bUpperTenEq (G H : Op four) : Prop :=
  G (LV.leaf q1) (LV.leaf q1) = H (LV.leaf q1) (LV.leaf q1) ∧
  G (LV.leaf q1) (LV.leaf q2) = H (LV.leaf q1) (LV.leaf q2) ∧
  G (LV.leaf q1) (LV.leaf q3) = H (LV.leaf q1) (LV.leaf q3) ∧
  G (LV.leaf q1) (LV.leaf q4) = H (LV.leaf q1) (LV.leaf q4) ∧
  G (LV.leaf q2) (LV.leaf q2) = H (LV.leaf q2) (LV.leaf q2) ∧
  G (LV.leaf q2) (LV.leaf q3) = H (LV.leaf q2) (LV.leaf q3) ∧
  G (LV.leaf q2) (LV.leaf q4) = H (LV.leaf q2) (LV.leaf q4) ∧
  G (LV.leaf q3) (LV.leaf q3) = H (LV.leaf q3) (LV.leaf q3) ∧
  G (LV.leaf q3) (LV.leaf q4) = H (LV.leaf q3) (LV.leaf q4) ∧
  G (LV.leaf q4) (LV.leaf q4) = H (LV.leaf q4) (LV.leaf q4)

def b12bNineEq (G : Op four) : Prop :=
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.center) (LV.center) = 𝟘 ∧
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.center) (LV.leaf q1) = 𝟘 ∧
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.center) (LV.leaf q2) = 𝟘 ∧
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.center) (LV.leaf q3) = 𝟘 ∧
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.leaf q1) (LV.leaf q2) = 𝟘 ∧
  opAdd (opMul (singletonMixed q1) G) (opMul G (singletonMixed q1))
    (LV.leaf q1) (LV.leaf q3) = 𝟘 ∧
  opAdd (opMul (singletonMixed q2) G) (opMul G (singletonMixed q2))
    (LV.center) (LV.leaf q2) = 𝟘 ∧
  opAdd (opMul (singletonMixed q2) G) (opMul G (singletonMixed q2))
    (LV.center) (LV.leaf q3) = 𝟘 ∧
  opAdd (opMul (singletonMixed q3) G) (opMul G (singletonMixed q3))
    (LV.center) (LV.leaf q3) = 𝟘

theorem b12bNineEq_of_invariant (G : Op four) (h : b12Invariant G) :
    b12bNineEq G := by
  have entry : ∀ i : Child four, ∀ u w : LV four,
      opAdd (opMul (singletonMixed i) G) (opMul G (singletonMixed i)) u w = 𝟘 := by
    intro i u w
    exact congrFun (congrFun (h i) u) w
  unfold b12bNineEq
  exact ⟨entry q1 (LV.center) (LV.center), entry q1 (LV.center) (LV.leaf q1), entry q1 (LV.center) (LV.leaf q2), entry q1 (LV.center) (LV.leaf q3), entry q1 (LV.leaf q1) (LV.leaf q2), entry q1 (LV.leaf q1) (LV.leaf q3), entry q2 (LV.center) (LV.leaf q2), entry q2 (LV.center) (LV.leaf q3), entry q3 (LV.center) (LV.leaf q3)⟩

theorem b12b_doubleZero_ext_leaves {G H : Op four}
    (hG : FullLie.DoubleZero G) (hH : FullLie.DoubleZero H)
    (hleaf : ∀ i j : Child four,
      G (LV.leaf i) (LV.leaf j) = H (LV.leaf i) (LV.leaf j)) : G = H := by
  have hc : comp G = comp H := by
    funext i j
    exact hleaf i j
  calc
    G = FullLie.ecomb (comp G) := FullLie.doubleZero_recon hG
    _ = FullLie.ecomb (comp H) := congrArg FullLie.ecomb hc
    _ = H := (FullLie.doubleZero_recon hH).symm

theorem b12b_doubleZero_symm_ext_ten {G H : Op four}
    (hG : FullLie.DoubleZero G) (hH : FullLie.DoubleZero H)
    (hSG : IsSymm G) (hSH : IsSymm H)
    (hten : b12bUpperTenEq G H) : G = H := by
  unfold b12bUpperTenEq at hten
  rcases hten with ⟨h11, h12, h13, h14, h22, h23, h24, h33, h34, h44⟩
  apply b12b_doubleZero_ext_leaves hG hH
  intro i j
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    rcases four_cases j with rfl | rfl | rfl | rfl
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact (hSG (LV.leaf q2) (LV.leaf q1)).trans
      (h12.trans (hSH (LV.leaf q1) (LV.leaf q2)))
  · exact h22
  · exact h23
  · exact h24
  · exact (hSG (LV.leaf q3) (LV.leaf q1)).trans
      (h13.trans (hSH (LV.leaf q1) (LV.leaf q3)))
  · exact (hSG (LV.leaf q3) (LV.leaf q2)).trans
      (h23.trans (hSH (LV.leaf q2) (LV.leaf q3)))
  · exact h33
  · exact h34
  · exact (hSG (LV.leaf q4) (LV.leaf q1)).trans
      (h14.trans (hSH (LV.leaf q1) (LV.leaf q4)))
  · exact (hSG (LV.leaf q4) (LV.leaf q2)).trans
      (h24.trans (hSH (LV.leaf q2) (LV.leaf q4)))
  · exact (hSG (LV.leaf q4) (LV.leaf q3)).trans
      (h34.trans (hSH (LV.leaf q3) (LV.leaf q4)))
  · exact h44

theorem b12b_forward_of_upperTen (G : Op four)
    (hG : b12Admissible G)
    (hten : b12bUpperTenEq G
      (opSmul (b12bNormalization G) b12RawForm)) :
    ∃ c : QStar, G = opSmul c b12RawForm := by
  refine ⟨b12bNormalization G, ?_⟩
  exact b12b_doubleZero_symm_ext_ten
    hG.1 (b12Smul_admissible (b12bNormalization G)).1
    hG.2.1 (b12Smul_admissible (b12bNormalization G)).2.1 hten

theorem b12b_target_of_upperTen
    (hcertificate : ∀ G : Op four, b12Admissible G →
      b12bUpperTenEq G (opSmul (b12bNormalization G) b12RawForm)) :
    b12Target := by
  intro G
  constructor
  · intro h
    exact b12b_forward_of_upperTen G h (hcertificate G h)
  · exact b12Target_reverse G

theorem b12b_target_of_nine_elimination
    (hElim : ∀ G : Op four, FullLie.DoubleZero G → IsSymm G →
      b12bNineEq G →
      b12bUpperTenEq G (opSmul (b12bNormalization G) b12RawForm)) :
    b12Target := by
  apply b12b_target_of_upperTen
  intro G hG
  exact hElim G hG.1 hG.2.1 (b12bNineEq_of_invariant G hG.2.2)

end PLie
end LocalStar
