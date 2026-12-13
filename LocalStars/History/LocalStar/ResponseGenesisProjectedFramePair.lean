module

public import LocalStar.ResponseGenesisActualOuterAction

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b22d_projected_pair_leaf (i : Child four)
    (v : LV four → QStar) :
    b13mPair (a3ProjectedInc i) v =
      v (LV.leaf i) + -(a3Quarter * b13hLeafSum v) := by
  calc
    b13mPair (a3ProjectedInc i) v =
        sumC four (fun j =>
          a3ProjectedInc i (LV.leaf j) * v (LV.leaf j)) := by
      unfold b13mPair
      rw [sumV_eq, a3_projectedInc_center i, zero_mul, zero_add]
    _ = sumC four (fun j =>
          delta i 𝟙 j * v (LV.leaf j) +
            -(a3Quarter * v (LV.leaf j))) := by
      apply sumC_congr
      intro j
      rw [a3_projectedInc_leaf i j]
      change (delta i 𝟙 j + -a3Quarter) * v (LV.leaf j) = _
      rw [right_distrib, neg_mul]
    _ = sumC four (fun j => delta i 𝟙 j * v (LV.leaf j)) +
          -sumC four (fun j => a3Quarter * v (LV.leaf j)) := by
      rw [sumC_add, sumC_neg]
    _ = v (LV.leaf i) + -(a3Quarter * b13hLeafSum v) := by
      rw [sumC_delta_mul, sumC_mul_left]
      rfl

theorem b22d_frame_leaf_sum (v : Cliff.V4 QStar) :
    b13hLeafSum (b22FrameLift v) = v.y1 := by
  change (b22FrameRead (b22FrameLift v)).y1 = v.y1
  exact congrArg Cliff.V4.y1 (b22_frame_read_lift v)

theorem b22d_projected_frame_pair (i : Child four)
    (v : Cliff.V4 QStar) :
    b13mPair (a3ProjectedInc i) (b22FrameLift v) =
      b22FrameLift v (LV.leaf i) + -(a3Quarter * v.y1) := by
  rw [b22d_projected_pair_leaf, b22d_frame_leaf_sum]

theorem b22d_frame_leaf_unfold (v : Cliff.V4 QStar)
    (i : Child four) :
    b22FrameLift v (LV.leaf i) =
      (((v.y1 * a3Quarter +
          v.y2 * b13c_transverse_1 (LV.leaf i)) +
          v.y3 * b13c_transverse_2 (LV.leaf i)) +
          v.y4 * b13c_transverse_3 (LV.leaf i)) := by
  change sumC four (fun j =>
    b22FrameCoeffs v j * b13xBasis j (LV.leaf i)) = _
  rw [sum4, zero_add]
  simp only [b13x_basis_q1, b13x_basis_q2,
    b13x_basis_q3, b13x_basis_q4, b13c_longitudinal_leaf]
  rfl

theorem b22d_cancel_cert :
    polyCheck
      ((((vv i0 + vv i1) + vv i2) + vv i3) + -vv i0)
      ((vv i1 + vv i2) + vv i3) = true := by
  decide +kernel

theorem b22d_cancel (a b c d : QStar) :
    (((a + b) + c) + d) + -a = (b + c) + d :=
  polyCheck_sound (lookup [a, b, c, d]) b22d_cancel_cert

theorem b22d_projected_frame_transverse (i : Child four)
    (v : Cliff.V4 QStar) :
    b13mPair (a3ProjectedInc i) (b22FrameLift v) =
      (v.y2 * b13c_transverse_1 (LV.leaf i) +
        v.y3 * b13c_transverse_2 (LV.leaf i)) +
        v.y4 * b13c_transverse_3 (LV.leaf i) := by
  rw [b22d_projected_frame_pair, b22d_frame_leaf_unfold]
  rw [mul_comm a3Quarter v.y1]
  exact b22d_cancel _ _ _ _

end PLie
end LocalStar
