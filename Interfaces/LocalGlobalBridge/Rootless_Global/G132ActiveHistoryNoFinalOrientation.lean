import Rootless_Global.G131ActiveHistoryFinalConfluence
import LocalStar.HistoryDuality

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaActiveHistory_not_localHistJ_factor
    {b : TreeN} {i j : Child b} (hij : i ≠ j)
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero)
    (g Ucd Udc : OmegaNode TreeN.zero → QStar)
    (Ecd Edc : QStar)
    (hcd : OmegaFiniteFreeResponse (d :: c :: vs) g Ucd Ecd)
    (hdc : OmegaFiniteFreeResponse (c :: d :: vs) g Udc Edc) :
    ¬ ∃ read : (OmegaNode TreeN.zero → QStar) → COp b,
        read Ucd = histJ i j ∧ read Udc = histJ j i := by
  intro hRead
  obtain ⟨read, hFirst, hSecond⟩ := hRead
  have hSame := (omegaActiveHistory_finalConfluence anchor vs ha c d
    g Ucd Udc Ecd Edc hcd hdc).1
  have hOperators : histJ j i = histJ i j := by
    calc
      histJ j i = read Udc := hSecond.symm
      _ = read Ucd := congrArg read hSame.symm
      _ = histJ i j := hFirst
  exact histJ_ne hij hOperators

end Rootless
end LocalStar
