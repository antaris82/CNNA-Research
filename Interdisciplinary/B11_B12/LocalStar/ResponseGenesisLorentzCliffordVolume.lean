module

public import LocalStar.ResponseLorentzB13GramIndependence
public import LocalStar.CliffordShell

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId

abbrev b21LorentzCliff : Cliff.Lv QStar (Cliff.C4 QStar) :=
  Cliff.clK (𝟙 + a3Quarter) (-𝟙) (-𝟙) (-𝟙)

def b21LorentzTop : Cliff.C4 QStar := Cliff.topG 𝟘 (𝟙 + 𝟙)

theorem b21_five_cert :
    polyCheck
      (((PE.one + PE.one) * (PE.one + PE.one)) + PE.one)
      (Cliff.fiveG PE.one) = true := by
  decide +kernel

theorem b21_four_plus_quarter_five :
    b12gFour * (𝟙 + a3Quarter) = Cliff.fiveG (𝟙 : QStar) := by
  calc
    b12gFour * (𝟙 + a3Quarter) =
        b12gFour * 𝟙 + b12gFour * a3Quarter := left_distrib _ _ _
    _ = b12gFour + 𝟙 := by
      rw [mul_one, b12g_four_mul_quarter]
    _ = Cliff.fiveG (𝟙 : QStar) := by
      have h := polyCheck_sound (lookup ([] : List QStar)) b21_five_cert
      change b12gFour + 𝟙 = Cliff.fiveG (𝟙 : QStar) at h
      exact h

theorem b21_neg_scalar_cert :
    polyCheck
      (((PE.one + PE.one) * (PE.one + PE.one)) *
        (((PE.one + Zorn.vv Zorn.i0) * -PE.one * -PE.one) * -PE.one))
      (-(((PE.one + PE.one) * (PE.one + PE.one)) * (PE.one + Zorn.vv Zorn.i0))) = true := by
  decide +kernel

theorem b21_lorentz_top_scalar :
    (𝟙 + 𝟙) * (𝟙 + 𝟙) *
      (((𝟙 + a3Quarter) * -𝟙 * -𝟙) * -𝟙) =
        -(Cliff.fiveG (𝟙 : QStar)) := by
  have h := polyCheck_sound (lookup [a3Quarter]) b21_neg_scalar_cert
  change (𝟙 + 𝟙) * (𝟙 + 𝟙) *
      (((𝟙 + a3Quarter) * -𝟙 * -𝟙) * -𝟙) =
      -(b12gFour * (𝟙 + a3Quarter)) at h
  rw [b21_four_plus_quarter_five] at h
  exact h

theorem b21_lorentz_top_sq :
    b21LorentzCliff.mul b21LorentzTop b21LorentzTop =
      b21LorentzCliff.scal (-(Cliff.fiveG (𝟙 : QStar))) := by
  have h := Cliff.top_sq (𝟙 + a3Quarter) (-𝟙) (-𝟙) (-𝟙) (𝟙 + 𝟙)
  rw [b21_lorentz_top_scalar] at h
  exact h

end PLie
end LocalStar
