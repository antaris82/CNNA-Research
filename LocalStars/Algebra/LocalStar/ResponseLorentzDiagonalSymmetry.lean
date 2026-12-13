module

public import LocalStar.ResponseLorentzDiagonalCore

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

/-! The actual mixed singleton response is a symmetric sum of two
outer products; no new response operator or arithmetic is introduced. -/

theorem b12e_mixPQ_outer (i : Child four) :
    mixPQ i =
      outer (a3ProjectedInc i) (act Qfull (incVec i)) := by
  unfold mixPQ ri
  rw [FullLie.respR_single i]
  change opMul Pfull (opMul (outer (incVec i) (incVec i)) Qfull) = _
  rw [a3_mul_outer_right_symm Qfull qFull_symm (incVec i) (incVec i)]
  rw [a3_mul_outer_left Pfull (incVec i) (act Qfull (incVec i))]
  rfl

theorem b12e_mixQP_outer (i : Child four) :
    mixQP i =
      outer (act Qfull (incVec i)) (a3ProjectedInc i) := by
  unfold mixQP ri
  rw [FullLie.respR_single i]
  change opMul Qfull (opMul (outer (incVec i) (incVec i)) Pfull) = _
  rw [a3_mul_outer_right_symm Pfull pFull_symm (incVec i) (incVec i)]
  rw [a3_mul_outer_left Qfull (incVec i) (act Pfull (incVec i))]
  rfl

theorem b12e_singletonMixed_outer (i : Child four) :
    singletonMixed i =
      opAdd
        (outer (a3ProjectedInc i) (act Qfull (incVec i)))
        (outer (act Qfull (incVec i)) (a3ProjectedInc i)) := by
  unfold singletonMixed
  rw [b12e_mixPQ_outer i, b12e_mixQP_outer i]

theorem b12e_singletonMixed_symm (i : Child four) :
    IsSymm (singletonMixed i) := by
  intro u w
  rw [b12e_singletonMixed_outer i]
  change
    a3ProjectedInc i u * act Qfull (incVec i) w +
      act Qfull (incVec i) u * a3ProjectedInc i w =
    a3ProjectedInc i w * act Qfull (incVec i) u +
      act Qfull (incVec i) w * a3ProjectedInc i u
  rw [mul_comm (a3ProjectedInc i u) (act Qfull (incVec i) w),
      mul_comm (act Qfull (incVec i) u) (a3ProjectedInc i w), add_comm]

theorem b12e_opMul_diag_swap (X Y : Op four)
    (hX : IsSymm X) (hY : IsSymm Y) (u : LV four) :
    opMul X Y u u = opMul Y X u u := by
  change
    sumV four (fun v => X u v * Y v u) =
    sumV four (fun v => Y u v * X v u)
  apply sumV_congr
  intro v
  rw [hY v u, hX v u, mul_comm (X u v) (Y u v)]

/-! An infinitesimal invariance equation collapses on its diagonal to a
single product. This uses the established QStar nonzero-two lemma through
b12d_two_cancel; it is not the still-open scalar leaf expansion. -/
theorem b12e_invariant_diag_mul_zero (G : Op four)
    (hG : IsSymm G) (hInv : b12Invariant G)
    (i : Child four) (u : LV four) :
    opMul (singletonMixed i) G u u = 𝟘 := by
  have hentry := congrFun (congrFun (hInv i) u) u
  change opMul (singletonMixed i) G u u +
    opMul G (singletonMixed i) u u = 𝟘 at hentry
  rw [b12e_opMul_diag_swap G (singletonMixed i)
    hG (b12e_singletonMixed_symm i) u] at hentry
  have hmul :
      (𝟙 + 𝟙) * opMul (singletonMixed i) G u u =
        (𝟙 + 𝟙) * (𝟘 : QStar) := by
    calc
      (𝟙 + 𝟙) * opMul (singletonMixed i) G u u =
          𝟙 * opMul (singletonMixed i) G u u +
            𝟙 * opMul (singletonMixed i) G u u :=
        right_distrib _ _ _
      _ = opMul (singletonMixed i) G u u +
            opMul (singletonMixed i) G u u := by rw [one_mul]
      _ = 𝟘 := hentry
      _ = (𝟙 + 𝟙) * (𝟘 : QStar) := (mul_zero _).symm
  exact b12d_two_cancel hmul

end PLie
end LocalStar
