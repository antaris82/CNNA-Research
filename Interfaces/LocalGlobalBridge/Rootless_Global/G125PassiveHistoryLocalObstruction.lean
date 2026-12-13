import Rootless_Global.G124PassiveHistoryDiamond
import LocalStar.HistoryDuality

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaPassiveDiamond_not_localHistJ_factor
    {b : TreeN} {i j : Child b} (hij : i ≠ j)
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero)
    (g U Uc Ud Ucd Udc : OmegaNode TreeN.zero → QStar)
    (E Ec Ed Ecd Edc : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hc : OmegaFiniteFreeResponse (c :: vs) U Uc Ec)
    (hd : OmegaFiniteFreeResponse (d :: vs) U Ud Ed)
    (hcd : OmegaFiniteFreeResponse (d :: c :: vs) Uc Ucd Ecd)
    (hdc : OmegaFiniteFreeResponse (c :: d :: vs) Ud Udc Edc) :
    ¬ ∃ read : (OmegaNode TreeN.zero → QStar) → COp b,
        read Ucd = histJ i j ∧ read Udc = histJ j i := by
  intro hRead
  obtain ⟨read, hFirst, hSecond⟩ := hRead
  have hSame : Ucd = Udc :=
    (omegaPassiveHistory_diamond anchor vs ha c d g U Uc Ud Ucd Udc
      E Ec Ed Ecd Edc hU hc hd hcd hdc).1
  have hOperators : histJ j i = histJ i j := by
    calc
      histJ j i = read Udc := hSecond.symm
      _ = read Ucd := congrArg read hSame.symm
      _ = histJ i j := hFirst
  exact histJ_ne hij hOperators

end Rootless
end LocalStar
