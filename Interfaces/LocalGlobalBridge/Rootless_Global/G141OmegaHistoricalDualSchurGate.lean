import Rootless_Global.G137OmegaSchurHistoryBridge
import LocalStar.Transitions
import LocalStar.HistoryDuality

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

/-- A single finite marked-star history retains a nonzero center-bearing
operator commutator, while the commutator of its nested Schur-reduced
counterparts is exactly zero. This is a concrete obstruction to trying
to reconstruct the historical operator from P alone. -/
theorem omegaMarkedHistory_R_nonzero_P_zero {b : TreeN}
    {i j : Child b} (hij : i ≠ j) :
    (∃ u w : LV b,
      comm (respR (pairSel i j)) (respR (single i)) u w ≠ 𝟘) ∧
    IsZeroOp (comm (respP (pairSel i j)) (respP (single i))) := by
  constructor
  · exact mandatory_RR_nonzero hij
  · exact nested_commP_zero (single_sub_pairSel i j)

/-- The local historical complex-plane operator is orientation-sensitive,
although the associated final (unoriented) selection is the same. -/
theorem omegaMarkedHistory_orientation_and_schurLoss {b : TreeN}
    {i j : Child b} (hij : i ≠ j) :
    (histJ i j j i = 𝟙) ∧
    (histJ j i j i = -𝟙) ∧
    IsZeroOp (comm (respP (pairSel i j)) (respP (single i))) := by
  refine ⟨histJ_orient hij, histJ_orient_rev hij, ?_⟩
  exact nested_commP_zero (single_sub_pairSel i j)

/-- Full dual Schur compatibility at the center-retaining chart: the
current covector pulled back along harmonic extension is the P-current.
No claim of an infinite Ω-node current sum is made. -/
theorem omegaMarkedR_dualSchur_pullback {b : TreeN}
    (A : Child b → Bool) (hA : ∃ i, A i = true)
    (f g : LV b → QStar) :
    respDual (respR A) (harmC A f) (harmC A g) =
      respDual (respP A) f g :=
  dual_schur_pullback A hA f g

end Rootless
end LocalStar
