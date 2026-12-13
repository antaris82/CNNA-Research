import Phase3_0199.GenesisFoilAdjacentTransport
import Rootless_Global.G738GreenHullMetric
import Rootless_Global.G249ResponseClockVersusHeight

open CSR TField
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o

theorem ff_foil_adjacent_root_clock_one (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    omegaComputedDistance (r249Base p b).root (r249Deep p b (TreeN.succ b) [c]).root = TreeN.one := by
  apply (r194PrimitiveAdjacent_iff_distance_one _ _).mp
  apply Or.inr
  change omegaParent o (omegaStep o p c.idx) = p
  exact omegaParent_step o p c.idx

theorem ff_foil_adjacent_green_clock_one (a p : N) (b : TreeN) (c : Child (r248Arity b)) :
    omegaGreenDipoleQuadratic a (r249Base p b).root (r249Deep p b (TreeN.succ b) [c]).root = (𝟙 : QStar) := by
  rw [omegaGreenDipoleQuadratic_eq_distance,ff_foil_adjacent_root_clock_one]
  change (𝟙 : QStar) + 𝟘 = 𝟙
  rw [add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_adjacent_root_clock_one
#print axioms LocalStar.Rootless.ff_foil_adjacent_green_clock_one
