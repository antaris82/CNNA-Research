module

public import LocalStar.ResponseGenesisEffectiveBirthUpdate

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b23w_historical_cert :
    polyCheck
      (vv i0 * vv i3 + -(vv i1 * vv i2))
      (vv i4 *
          ((vv i0 + -(vv i1 * vv i5)) * (vv i3 * vv i5) +
            -((vv i1 * vv i5) * (vv i2 + -(vv i3 * vv i5)))) +
        (PE.one + -(vv i4 * vv i5)) *
          (vv i0 * vv i3 + -(vv i1 * vv i2))) = true := by
  decide +kernel

theorem b23w_historical_ring
    (ni oi nj oj t a : QStar) (ht : t * a = 𝟙) :
    ni * oj + -(oi * nj) =
      t * ((ni + -(oi * a)) * (oj * a) +
        -((oi * a) * (nj + -(oj * a)))) := by
  have h := polyCheck_sound
    (lookup [ni, oi, nj, oj, t, a]) b23w_historical_cert
  change ni * oj + -(oi * nj) =
      t * ((ni + -(oi * a)) * (oj * a) +
        -((oi * a) * (nj + -(oj * a)))) +
      (𝟙 + -(t * a)) * (ni * oj + -(oi * nj)) at h
  rw [ht, add_neg_cancel, zero_mul, add_zero] at h
  exact h

theorem b23w_historical_leaf : b23tHistoricalLeafGoal := by
  intro i j
  rw [b15_last_transition_wedge (LV.leaf i) (LV.leaf j)]
  change ind (single q4 i) * ind (b15Stage3 j) +
      -(ind (b15Stage3 i) * ind (single q4 j)) =
    b23vOldCount *
      ((ind (single q4 i) + -(ind (b15Stage3 i) * b23vOldInv)) *
        (ind (b15Stage3 j) * b23vOldInv) +
        -((ind (b15Stage3 i) * b23vOldInv) *
          (ind (single q4 j) + -(ind (b15Stage3 j) * b23vOldInv))))
  exact b23w_historical_ring _ _ _ _ _ _ b23v_old_cancel
end PLie
end LocalStar
