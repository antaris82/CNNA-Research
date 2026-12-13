module

public import LocalStar.ResponseGenesisLieFrame
public import LocalStar.ResponseLorentzDiagonalSymmetry

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b22c_longitudinal_of_inc (i : Child four) :
    act Qfull (incVec i) = b13c_longitudinal :=
  qInc_eq i q1

theorem b22c_actual_mixed_outer (i : Child four) :
    singletonMixed i =
      opAdd (outer (a3ProjectedInc i) b13c_longitudinal)
        (outer b13c_longitudinal (a3ProjectedInc i)) := by
  rw [b12e_singletonMixed_outer i, b22c_longitudinal_of_inc i]

theorem b22c_actual_action_factor (i : Child four)
    (v : LV four → QStar) (u : LV four) :
    act (singletonMixed i) v u =
      a3ProjectedInc i u * b13mPair b13c_longitudinal v +
      b13c_longitudinal u * b13mPair (a3ProjectedInc i) v := by
  rw [b22c_actual_mixed_outer i]
  change sumV four (fun w =>
      (a3ProjectedInc i u * b13c_longitudinal w +
        b13c_longitudinal u * a3ProjectedInc i w) * v w) =
    a3ProjectedInc i u * sumV four (fun w => b13c_longitudinal w * v w) +
    b13c_longitudinal u * sumV four (fun w => a3ProjectedInc i w * v w)
  calc
    _ = sumV four (fun w =>
        a3ProjectedInc i u * (b13c_longitudinal w * v w) +
        b13c_longitudinal u * (a3ProjectedInc i w * v w)) := by
          apply sumV_congr
          intro w
          rw [right_distrib, mul_assoc, mul_assoc]
    _ = _ := by
      rw [sumV_add, sumV_mul_left, sumV_mul_left]

theorem b22c_longitudinal_frame_pair (v : Cliff.V4 QStar) :
    b13mPair b13c_longitudinal (b22FrameLift v) =
      v.y1 * b21LorentzD1 := by
  calc
    b13mPair b13c_longitudinal (b22FrameLift v) =
        b13mPair (b22FrameLift v) b13c_longitudinal :=
      b13m_pair_symm _ _
    _ = b13mGram (b22FrameLift v) b13c_longitudinal :=
      (b13m_gram_eigen_pos _ _ b13g_J_longitudinal).symm
    _ = b13mGram (b22FrameLift v) (b13xBasis q1) := by
      rw [b13x_basis_q1]
    _ = b22FrameCoeffs v q1 * b13xDiagonal q1 :=
      b13y_gram_combine _ _
    _ = v.y1 * b21LorentzD1 := rfl

theorem b22c_actual_frame_factor (i : Child four)
    (v : Cliff.V4 QStar) :
    b22ActualResponseFrame i v =
      b22FrameRead (fun u =>
        a3ProjectedInc i u *
          b13mPair b13c_longitudinal (b22FrameLift v) +
        b13c_longitudinal u *
          b13mPair (a3ProjectedInc i) (b22FrameLift v)) := by
  unfold b22ActualResponseFrame
  exact congrArg b22FrameRead
    (funext (fun u => b22c_actual_action_factor i (b22FrameLift v) u))

end PLie
end LocalStar
