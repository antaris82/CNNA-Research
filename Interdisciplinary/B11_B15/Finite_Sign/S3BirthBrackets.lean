import Finite_Sign.S2BirthOperator
import LocalStar.ResponseFullLieTransport

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

def birthFull (A B : Child b → Bool) : Op b :=
  comm (respR B) (respR A)

theorem birthFull_comp (A B : Child b → Bool) :
    comp (birthFull A B) = birthOp A B := rfl

theorem birthFull_doubleZero (A B : Child b → Bool) :
    FullLie.DoubleZero (birthFull A B) :=
  FullLie.doubleZero_comm
    (FullLie.respR_doubleZero B) (FullLie.respR_doubleZero A)

theorem birthFull_skew (A B : Child b → Bool) :
    IsSkew (birthFull A B) :=
  comm_skew (respR_symm B) (respR_symm A)

theorem skew_comm_of_skew {X Y : Op b}
    (hX : IsSkew X) (hY : IsSkew Y) : IsSkew (comm X Y) := by
  intro u v
  have hXY : opMul X Y v u = opMul Y X u v := by
    unfold opMul
    apply sumV_congr
    intro z
    rw [hX v z, hY z u, neg_mul_neg, mul_comm]
  have hYX : opMul Y X v u = opMul X Y u v := by
    unfold opMul
    apply sumV_congr
    intro z
    rw [hY v z, hX z u, neg_mul_neg, mul_comm]
  change opMul X Y u v + -opMul Y X u v =
    -(opMul X Y v u + -opMul Y X v u)
  rw [hXY, hYX, neg_sub_eq]

theorem birthFull_pair_bracket_doubleZero (A B C D : Child b → Bool) :
    FullLie.DoubleZero (comm (birthFull A B) (birthFull C D)) :=
  FullLie.doubleZero_comm (birthFull_doubleZero A B)
    (birthFull_doubleZero C D)

theorem birthFull_pair_bracket_skew (A B C D : Child b → Bool) :
    IsSkew (comm (birthFull A B) (birthFull C D)) :=
  skew_comm_of_skew (birthFull_skew A B) (birthFull_skew C D)

theorem birthOp_star_bracket (A B C D : Child b → Bool) :
    FullLie.starComm (birthOp A B) (birthOp C D) =
      comp (comm (birthFull A B) (birthFull C D)) := by
  exact (FullLie.comp_comm (birthFull_doubleZero A B)
    (birthFull_doubleZero C D)).symm

theorem birthOp_star_bracket_skew (A B C D : Child b → Bool) :
    IsSkewC (FullLie.starComm (birthOp A B) (birthOp C D)) := by
  rw [birthOp_star_bracket]
  exact comp_skew (birthFull_pair_bracket_skew A B C D)

theorem birthFull_pair_bracket_lieGen (A B C D : Child b → Bool) :
    LieGen RespFam (comm (birthFull A B) (birthFull C D)) :=
  (FullLie.lieGen_respFam_iff _).2
    (birthFull_pair_bracket_doubleZero A B C D)

end LocalStar

