import Rootless_Global.G48ComputedDistanceCovariance
import Rootless_Global.G0yFiniteCutSuperposition
import Rootless_Global.G0rFiniteEnergyLists

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Reindexing an elementary finite sum along a list map uses no
    injectivity assumption. Distinctness is required later, for cuts. -/
private theorem omegaFiniteCut_sum_map {α β : Type} (L : List α)
    (f : β → QStar) (h : α → β) :
    sumL (mapL h L) f = sumL L (fun x => f (h x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      change f (h x) + sumL (mapL h xs) f =
        f (h x) + sumL xs (fun z => f (h z))
      rw [ih]

/-- Each distinct primitive cut carries exactly the square of its own
    coefficient, with no hidden effective edge weights. -/
theorem omegaFiniteCutSum_cost_from_coefficient
    (a : QStar) (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hL : NodupL (mapL Prod.fst L))
    (p : OmegaOrientedEdge TreeN.zero × QStar) (hp : InL p L) :
    omegaEdgeCost TreeN.zero (omegaFiniteCutSum a L) p.1 = p.2 * p.2 := by
  unfold omegaEdgeCost
  rw [omegaFiniteCutSum_drop_unique a L hL p.1 p.2 hp,
    neg_mul_neg]

/-- Exact primitive energy of an arbitrary finite sum of distinct cut
    potentials: the finite Dirichlet energy is the coefficient norm.
    This is independent of LocalStar, charts and any limiting process. -/
theorem omegaFiniteCutSum_energyOn_exact
    (a : QStar) (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hL : NodupL (mapL Prod.fst L)) :
    omegaEnergyOn TreeN.zero (omegaFiniteCutSum a L) (mapL Prod.fst L) =
      sumL L (fun x => x.2 * x.2) := by
  unfold omegaEnergyOn
  rw [omegaFiniteCut_sum_map]
  apply sumL_congr
  intro p hp
  exact omegaFiniteCutSum_cost_from_coefficient a L hL p hp

/-- The same exact energy survives a different enumeration of the
    *same distinct edges*, using the existing primitive permutation law. -/
theorem omegaFiniteCutSum_energyOn_reordered
    (a : QStar) (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hL : NodupL (mapL Prod.fst L))
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hmem : ∀ e : OmegaOrientedEdge TreeN.zero,
      InL e F ↔ InL e (mapL Prod.fst L)) :
    omegaEnergyOn TreeN.zero (omegaFiniteCutSum a L) F =
      sumL L (fun x => x.2 * x.2) := by
  have he := omegaEnergyOn_perm TreeN.zero
    (omegaFiniteCutSum a L) F (mapL Prod.fst L) hF hL hmem
  exact he.trans (omegaFiniteCutSum_energyOn_exact a L hL)

end Rootless
end LocalStar
