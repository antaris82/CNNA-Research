module

public import LocalStar.ResponseLorentzUniqueness

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open Origin

/-- On the already established DoubleZero carrier, the response-derived
    form J=Q-P is an involution.  The ambient five-vertex matrix is not
    invertible: its square is uDZ, not the full labelled identity. -/
theorem b13_rawForm_square :
    opMul b12RawForm b12RawForm = FullLie.uDZ four := by
  funext u w
  unfold b12RawForm
  rw [opMul_sub_left Qfull Pfull (opSub Qfull Pfull) u w]
  rw [opMul_sub_right Qfull Pfull Qfull u w,
      opMul_sub_right Qfull Pfull Pfull u w]
  rw [qFull_idem, qP_zero, pQ_zero, pFull_idem]
  change (Qfull u w + -(𝟘 : QStar)) +
    -((𝟘 : QStar) + -Pfull u w) = FullLie.uDZ four u w
  rw [neg_zero, add_zero, zero_add, neg_neg]
  exact (add_comm (Qfull u w) (Pfull u w)).trans
    (congrFun (congrFun fullUnit_split u) w)

/-- A two-sided inverse statement *within the existing DoubleZero algebra*. -/
theorem b13_rawForm_left_inverse (X : Op four)
    (hX : FullLie.DoubleZero X) :
    opMul b12RawForm (opMul b12RawForm X) = X := by
  calc
    opMul b12RawForm (opMul b12RawForm X) =
        opMul (opMul b12RawForm b12RawForm) X :=
      (opMul_assoc b12RawForm b12RawForm X).symm
    _ = opMul (FullLie.uDZ four) X := by rw [b13_rawForm_square]
    _ = X := FullLie.uDZ_mul hX

theorem b13_rawForm_right_inverse (X : Op four)
    (hX : FullLie.DoubleZero X) :
    opMul (opMul X b12RawForm) b12RawForm = X := by
  calc
    opMul (opMul X b12RawForm) b12RawForm =
        opMul X (opMul b12RawForm b12RawForm) :=
      opMul_assoc X b12RawForm b12RawForm
    _ = opMul X (FullLie.uDZ four) := by rw [b13_rawForm_square]
    _ = X := FullLie.mul_uDZ hX

/-- The existing P/Q-mixed singleton response has exactly its original
    off-diagonal P/Q block, not an independently chosen operator. -/
theorem b13_mixed_PQ (i : Child four) :
    opMul Pfull (opMul (singletonMixed i) Qfull) = mixPQ i := by
  rw [b12_K_mul_Q, b12_P_mul_mixPQ]

theorem b13_mixed_QP (i : Child four) :
    opMul Qfull (opMul (singletonMixed i) Pfull) = mixQP i := by
  rw [b12_K_mul_P, b12_Q_mul_mixQP]

/-- Both diagonal blocks of each selected mixed response vanish. -/
theorem b13_mixed_PP_zero (i : Child four) :
    opMul Pfull (opMul (singletonMixed i) Pfull) = opZero := by
  rw [b12_K_mul_P, b12_P_mul_mixQP]

theorem b13_mixed_QQ_zero (i : Child four) :
    opMul Qfull (opMul (singletonMixed i) Qfull) = opZero := by
  rw [b12_K_mul_Q, b12_Q_mul_mixPQ]

/-- The existing Response-derived boosts have vanishing J-anticommutator;
    this is only the symmetric-generator version of infinitesimal
    skew-adjointness, not a new definition of the Lorentz Lie algebra. -/
theorem b13_boost_J_anticomm (i : Child four) :
    opAdd (opMul (singletonMixed i) b12RawForm)
          (opMul b12RawForm (singletonMixed i)) = opZero :=
  b12RawForm_invariant i

/-- Commutators of the symmetric mixed singleton responses are
    skew-symmetric for the original ambient symmetric coordinate pairing. -/
theorem b13_boost_comm_skew (i j : Child four) :
    IsSkew (comm (singletonMixed i) (singletonMixed j)) :=
  comm_skew (b12e_singletonMixed_symm i)
            (b12e_singletonMixed_symm j)

/-- The nonzero rotation-type commutator is inherited directly from B1.1. -/
theorem b13_nonzero_comm_12 :
    comm (singletonMixed q1) (singletonMixed q2) ≠ opZero :=
  singletonMixed_comm_q12_ne_zero

end PLie
end LocalStar
