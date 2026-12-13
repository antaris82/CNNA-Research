module

public import LocalStar.ResponseLorentzB13GenesisBridge

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b16_stage4_sigma (u : LV four) :
    sigR b15Stage4 u = b12gFour * b13c_longitudinal u := by
  cases u with
  | center =>
    have hc : card (K := QStar) four b15Stage4 = natCast four := by
      rw [card_eq_sum]
      calc
        sumC four (fun i => ind (K := QStar) (b15Stage4 i)) =
            sumC four (fun _ => (𝟙 : QStar)) := by
          apply sumC_congr
          intro i
          rw [b15_stage4_full i, ind_true]
        _ = natCast four := sumC_one four
    change -(card (K := QStar) four b15Stage4) =
      b12gFour * b13c_longitudinal LV.center
    rw [hc, b13n_natCast_four, b13c_longitudinal_center]
    rw [mul_neg, mul_one]
  | leaf i =>
    change ind (K := QStar) (b15Stage4 i) =
      b12gFour * b13c_longitudinal (LV.leaf i)
    rw [b15_stage4_full i, ind_true, b13c_longitudinal_leaf]
    exact b12g_four_mul_quarter.symm

theorem b16_single_sigma (u : LV four) :
    sigR (single q4) u = incVec q4 u := by
  cases u with
  | center =>
    change -(card (K := QStar) four (single q4)) = incVec q4 LV.center
    rw [card_single_one, incVec_center]
  | leaf i =>
    change ind (K := QStar) (single q4 i) = incVec q4 (LV.leaf i)
    rw [incVec_leaf]
    exact ind_single q4 i

theorem b16_stage3_sigma (u : LV four) :
    sigR b15Stage3 u = b12gFour * b13c_longitudinal u + -incVec q4 u := by
  have hs := sigR_split b15_stage3_subset u
  rw [b15_last_birth, b16_single_sigma u, b16_stage4_sigma u] at hs
  calc
    sigR b15Stage3 u =
        (incVec q4 u + sigR b15Stage3 u) + -incVec q4 u := by
      rw [add_comm (incVec q4 u) (sigR b15Stage3 u), add_assoc,
        add_neg_cancel, add_zero]
    _ = b12gFour * b13c_longitudinal u + -incVec q4 u := by
      rw [← hs]

theorem b16_wedge_cert :
    polyCheck
      (vv i0 * (vv i4 * vv i3 + -vv i2) +
        -((vv i4 * vv i1 + -vv i0) * vv i2))
      (vv i4 * (vv i0 * vv i3 + -(vv i1 * vv i2))) = true := by
  decide +kernel

theorem b16_last_wedge_longitudinal (u w : LV four) :
    b15LastTransition u w =
      b12gFour * wedge (incVec q4) b13c_longitudinal u w := by
  calc
    b15LastTransition u w =
        wedge (sigR (single q4)) (sigR b15Stage3) u w :=
      b15_last_transition_wedge u w
    _ = b12gFour * wedge (incVec q4) b13c_longitudinal u w := by
      change sigR (single q4) u * sigR b15Stage3 w +
          -(sigR b15Stage3 u * sigR (single q4) w) =
        b12gFour * (incVec q4 u * b13c_longitudinal w +
          -(b13c_longitudinal u * incVec q4 w))
      rw [b16_single_sigma u, b16_single_sigma w,
        b16_stage3_sigma u, b16_stage3_sigma w]
      exact polyCheck_sound
        (lookup [incVec q4 u, b13c_longitudinal u,
          incVec q4 w, b13c_longitudinal w, b12gFour])
        b16_wedge_cert

theorem b16_incVec_PQ (u : LV four) :
    incVec q4 u = a3ProjectedInc q4 u + b13c_longitudinal u := by
  cases u with
  | center =>
    rw [incVec_center, a3_projectedInc_center, b13c_longitudinal_center,
      zero_add]
  | leaf i =>
    rw [incVec_leaf, a3_projectedInc_leaf, b13c_longitudinal_leaf]
    change delta q4 𝟙 i =
      (delta q4 𝟙 i + -a3Quarter) + a3Quarter
    rw [add_assoc, neg_add_cancel, add_zero]

theorem b16_last_wedge_transverse (u w : LV four) :
    b15LastTransition u w =
      b12gFour * wedge (a3ProjectedInc q4) b13c_longitudinal u w := by
  calc
    b15LastTransition u w =
        b12gFour * wedge (incVec q4) b13c_longitudinal u w :=
      b16_last_wedge_longitudinal u w
    _ = b12gFour * wedge (a3ProjectedInc q4) b13c_longitudinal u w := by
      rw [show incVec q4 =
          (fun z => a3ProjectedInc q4 z + b13c_longitudinal z) from
        funext b16_incVec_PQ]
      rw [wedge_add_self]

end PLie
end LocalStar
