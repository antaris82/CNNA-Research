module

public import LocalStar.ResponseGenesisEffectiveBirthUpdate

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b23w_full_card :
    card (K := QStar) four b15Stage4 =
      card (K := QStar) four (fun _ => true) := by
  rw [card_eq_sum, card_eq_sum]
  apply sumC_congr
  intro i
  rw [b15_stage4_full i]

theorem b23w_quarter_eq_new_inv : a3Quarter = b23vNewInv := by
  unfold a3Quarter b23vNewInv
  rw [b23w_full_card]

theorem b23w_projected_old (i : Child four)
    (hi : b15Stage3 i = true)
    (hn : single q4 i = false) (hne : q4 ≠ i) :
    a3ProjectedInc q4 (LV.leaf i) =
      b23tUpdateRate * b23tBirthInnovation (LV.leaf i) := by
  rw [a3_projectedInc_leaf q4 i, delta_ne (𝟙 : QStar) hne.symm,
    b23v_old_innovation i hi hn, b23v_rate]
  change (𝟘 : QStar) + -a3Quarter =
    (b23vOldCount * b23vNewInv) * -b23vOldInv
  rw [zero_add, b23w_quarter_eq_new_inv]
  exact b23v_scalars.2.1

theorem b23w_projected_new :
    a3ProjectedInc q4 (LV.leaf q4) =
      b23tUpdateRate * b23tBirthInnovation (LV.leaf q4) := by
  rw [a3_projectedInc_leaf q4 q4, delta_self,
    b23u_birth_new_unit, b23v_rate, mul_one]
  change (𝟙 : QStar) + -a3Quarter =
    b23vOldCount * b23vNewInv
  rw [b23w_quarter_eq_new_inv]
  exact b23v_scalars.2.2

theorem b23w_projected_birth (u : LV four) :
    a3ProjectedInc q4 u =
      b23tUpdateRate * b23tBirthInnovation u := by
  cases u with
  | center =>
    rw [a3_projectedInc_center]
    change (𝟘 : QStar) = b23tUpdateRate * 𝟘
    exact (mul_zero _).symm
  | leaf i =>
    rcases four_cases i with hi | hi | hi | hi <;> subst i
    · exact b23w_projected_old q1 rfl rfl (by decide)
    · exact b23w_projected_old q2 rfl rfl (by decide)
    · exact b23w_projected_old q3 rfl rfl (by decide)
    · exact b23w_projected_new

theorem b23w_mixed_cert :
    polyCheck
      ((vv i0 * vv i1) * vv i2 + vv i3 * (vv i0 * vv i4))
      (vv i0 * (vv i1 * vv i2 + vv i3 * vv i4)) = true := by
  decide +kernel

theorem b23w_mixed_innovation : b23tMixedInnovationGoal := by
  intro u w
  rw [b22c_actual_mixed_outer q4]
  change a3ProjectedInc q4 u * b13c_longitudinal w +
    b13c_longitudinal u * a3ProjectedInc q4 w = _
  rw [b23w_projected_birth u, b23w_projected_birth w]
  exact polyCheck_sound
    (lookup [b23tUpdateRate, b23tBirthInnovation u,
      b13c_longitudinal w, b13c_longitudinal u,
      b23tBirthInnovation w]) b23w_mixed_cert
end PLie
end LocalStar
