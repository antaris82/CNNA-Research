module

public import LocalStar.ResponseLorentzB13ZeroSum

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13g_uDZ_fixes_zeroSum (g : LV four → QStar)
    (hz : sumV four g = 𝟘) (u : LV four) :
    act (FullLie.uDZ four) g u = g u := by
  change sumV four (fun w =>
    (dV w u + -FullLie.sInv four) * g w) = g u
  rw [sumV_congr (fun w => by rw [right_distrib, neg_mul, dV_symm]),
    sumV_sub, sumV_dV, sumV_mul_left, hz, mul_zero, neg_zero, add_zero]

theorem b13g_Q_action (g : LV four → QStar) (u : LV four) :
    act Qfull g u =
      act (FullLie.uDZ four) g u + -act Pfull g u := by
  change sumV four (fun w =>
    (FullLie.uDZ four u w + -Pfull u w) * g w) =
    sumV four (fun w => FullLie.uDZ four u w * g w) +
      -sumV four (fun w => Pfull u w * g w)
  rw [sumV_congr (fun w => by rw [right_distrib, neg_mul]), sumV_sub]

theorem b13g_J_action (g : LV four → QStar) (u : LV four) :
    act b12RawForm g u = act Qfull g u + -act Pfull g u := by
  change sumV four (fun w =>
    (Qfull u w + -Pfull u w) * g w) =
    sumV four (fun w => Qfull u w * g w) +
      -sumV four (fun w => Pfull u w * g w)
  rw [sumV_congr (fun w => by rw [right_distrib, neg_mul]), sumV_sub]

theorem b13g_longitudinal_P_zero (u : LV four) :
    act Pfull b13c_longitudinal u = 𝟘 := by
  exact ((pFull_kernel b13c_longitudinal).2
    (fun i j => (b13c_longitudinal_leaf i).trans
      (b13c_longitudinal_leaf j).symm)) u

theorem b13g_J_longitudinal (u : LV four) :
    act b12RawForm b13c_longitudinal u = b13c_longitudinal u := by
  calc
    act b12RawForm b13c_longitudinal u =
        act Qfull b13c_longitudinal u + -act Pfull b13c_longitudinal u :=
      b13g_J_action b13c_longitudinal u
    _ = (act (FullLie.uDZ four) b13c_longitudinal u +
        -act Pfull b13c_longitudinal u) + -act Pfull b13c_longitudinal u := by
      rw [b13g_Q_action]
    _ = (b13c_longitudinal u + -𝟘) + -𝟘 := by
      rw [b13g_uDZ_fixes_zeroSum b13c_longitudinal
        b13z_longitudinal_sum_zero u, b13g_longitudinal_P_zero u]
    _ = b13c_longitudinal u := by simp only [neg_zero, add_zero]

theorem b13g_J_on_transverse (g : LV four → QStar)
    (hc : g LV.center = 𝟘) (hz : sumV four g = 𝟘) (u : LV four) :
    act b12RawForm g u = -g u := by
  have hp : act Pfull g u = g u := pFull_fix g hc hz u
  calc
    act b12RawForm g u = act Qfull g u + -act Pfull g u :=
      b13g_J_action g u
    _ = (act (FullLie.uDZ four) g u + -act Pfull g u) +
        -act Pfull g u := by rw [b13g_Q_action]
    _ = (g u + -g u) + -g u := by
      rw [b13g_uDZ_fixes_zeroSum g hz u, hp]
    _ = -g u := by rw [add_neg_cancel, zero_add]

theorem b13g_J_transverse_1 (u : LV four) :
    act b12RawForm b13c_transverse_1 u = -b13c_transverse_1 u :=
  b13g_J_on_transverse b13c_transverse_1
    (by change hf * ((𝟘 : QStar) + 𝟘) = 𝟘
        rw [add_zero, mul_zero])
    b13z_transverse_1_sum_zero u

theorem b13g_J_transverse_2 (u : LV four) :
    act b12RawForm b13c_transverse_2 u = -b13c_transverse_2 u :=
  b13g_J_on_transverse b13c_transverse_2
    (by change hf * ((𝟘 : QStar) + 𝟘) = 𝟘
        rw [add_zero, mul_zero])
    b13z_transverse_2_sum_zero u

theorem b13g_J_transverse_3 (u : LV four) :
    act b12RawForm b13c_transverse_3 u = -b13c_transverse_3 u :=
  b13g_J_on_transverse b13c_transverse_3
    (by change hf * ((𝟘 : QStar) + 𝟘) = 𝟘
        rw [add_zero, mul_zero])
    b13z_transverse_3_sum_zero u

end PLie
end LocalStar
