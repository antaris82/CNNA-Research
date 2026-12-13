module

public import LocalStar.ResponseLorentzB13GenesisWedge

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b17_projected_sum_zero :
    sumV four (a3ProjectedInc q4) = 𝟘 := by
  change sumV four (fun u =>
    sumV four (fun w => Pfull u w * incVec q4 w)) = 𝟘
  rw [sumV_swap]
  exact sumV_eq_zero (fun w => by
    rw [sumV_mul_right, (pFull_pCarrier.1).2 w, zero_mul])

theorem b17_J_projected (u : LV four) :
    act b12RawForm (a3ProjectedInc q4) u =
      -a3ProjectedInc q4 u :=
  b13g_J_on_transverse (a3ProjectedInc q4)
    (a3_projectedInc_center q4) b17_projected_sum_zero u

theorem b17_mixed_outer (u w : LV four) :
    singletonMixed q4 u w =
      a3ProjectedInc q4 u * b13c_longitudinal w +
        b13c_longitudinal u * a3ProjectedInc q4 w := by
  rw [b12e_singletonMixed_outer q4, qInc_eq q4 q1]
  rfl

theorem b17_wedge_mul_rawForm (u w : LV four) :
    opMul (wedge (a3ProjectedInc q4) b13c_longitudinal)
      b12RawForm u w = singletonMixed q4 u w := by
  calc
    opMul (wedge (a3ProjectedInc q4) b13c_longitudinal)
        b12RawForm u w =
        opMul (opSub
          (outer (a3ProjectedInc q4) b13c_longitudinal)
          (outer b13c_longitudinal (a3ProjectedInc q4)))
          b12RawForm u w := rfl
    _ = opMul (outer (a3ProjectedInc q4) b13c_longitudinal)
          b12RawForm u w +
          -opMul (outer b13c_longitudinal (a3ProjectedInc q4))
            b12RawForm u w :=
      opMul_sub_left _ _ _ u w
    _ = outer (a3ProjectedInc q4)
          (act b12RawForm b13c_longitudinal) u w +
          -outer b13c_longitudinal
            (act b12RawForm (a3ProjectedInc q4)) u w := by
      rw [a3_mul_outer_right_symm b12RawForm b12RawForm_symm
        (a3ProjectedInc q4) b13c_longitudinal,
        a3_mul_outer_right_symm b12RawForm b12RawForm_symm
          b13c_longitudinal (a3ProjectedInc q4)]
    _ = a3ProjectedInc q4 u * b13c_longitudinal w +
          b13c_longitudinal u * a3ProjectedInc q4 w := by
      change a3ProjectedInc q4 u *
        act b12RawForm b13c_longitudinal w +
        -(b13c_longitudinal u *
          act b12RawForm (a3ProjectedInc q4) w) = _
      rw [b13g_J_longitudinal w, b17_J_projected w, mul_neg, neg_neg]
    _ = singletonMixed q4 u w := (b17_mixed_outer u w).symm

theorem b17_last_transition_lorentz_entry (u w : LV four) :
    opMul b15LastTransition b12RawForm u w =
      b12gFour * singletonMixed q4 u w := by
  have hw : b15LastTransition =
      opSmul b12gFour
        (wedge (a3ProjectedInc q4) b13c_longitudinal) := by
    funext x y
    exact b16_last_wedge_transverse x y
  calc
    opMul b15LastTransition b12RawForm u w =
        opMul (opSmul b12gFour
          (wedge (a3ProjectedInc q4) b13c_longitudinal))
          b12RawForm u w := by rw [hw]
    _ = b12gFour * opMul
          (wedge (a3ProjectedInc q4) b13c_longitudinal)
          b12RawForm u w :=
      opMul_smul_left b12gFour
        (wedge (a3ProjectedInc q4) b13c_longitudinal)
        b12RawForm u w
    _ = b12gFour * singletonMixed q4 u w := by
      rw [b17_wedge_mul_rawForm]

theorem b17_last_transition_lorentz :
    opMul b15LastTransition b12RawForm =
      opSmul b12gFour (singletonMixed q4) := by
  funext u w
  exact b17_last_transition_lorentz_entry u w

end PLie
end LocalStar
