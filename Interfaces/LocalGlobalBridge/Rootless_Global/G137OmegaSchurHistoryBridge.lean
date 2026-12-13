import Rootless_Global.G136OmegaMarkedRBridge
import LocalStar.HistoryDuality
import LocalStar.StarSimplex
import LocalStar.Duality

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

/-- **H5:** The same selected primitive R chart admits the exact local
center-pivot elimination, rather than a mere principal submatrix. -/
theorem omegaMarkedR_centerSchur_exact {b : TreeN}
    (A : Child b → Bool) (i j : Child b) :
    pivotElim (respR A) LV.center (LV.leaf i) (LV.leaf j) =
      respP A (LV.leaf i) (LV.leaf j) :=
  pivotElim_respR A i j

/-- The dual response agrees after harmonic extension of the eliminated
center. The comparison is carried out on the same labelled local carrier. -/
theorem omegaMarkedR_dual_afterSchur {b : TreeN}
    (A : Child b → Bool) (hA : ∃ i, A i = true)
    (f h : LV b → QStar) :
    respDual (respR A) (harmC A f) h = respDual (respP A) f h :=
  dual_schur_compat A hA f h

/-- **H6 obstruction:** for two distinct children the pre-elimination R
history carries opposite, unequal complex-plane operators, but the nested
center-eliminated P history commutator vanishes identically. -/
theorem omegaMarkedR_history_vs_schur {b : TreeN}
    {i j : Child b} (hij : i ≠ j) :
    histJ j i ≠ histJ i j ∧
      (∀ u w : LV b,
        comm (respP (pairSel i j)) (respP (single i)) u w = 𝟘) := by
  constructor
  · exact histJ_ne hij
  · intro u w
    exact nested_commP_zero (single_sub_pairSel i j) u w

/-- Historical orientation flips when two primitive labelled directions
exchange their order; it is not a canonical unlabelled orientation. -/
theorem omegaMarkedR_histOrientation_reverse {b : TreeN}
    {i j : Child b} (hij : i ≠ j) :
    histJ j i j i = -histJ i j j i :=
  histJ_opposite hij j i

end Rootless
end LocalStar
