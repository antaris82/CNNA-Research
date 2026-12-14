import Phase3_0201.FoilProtectedFeeder
import Phase3_0201.FoilProtectedOverlap
import Phase3_0200.FoilNativeFlow

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy

def ffEWFeederPhaseState (g : FFLateralSite) (b f n : TreeN)
    (c : Child (r248Arity b)) (x y : F) : H (ffFoilFeederAnchor g) :=
  let p := ffFoilFeederAnchor g
  ffDRPProtectedRounds p g f
    (ffFoilProtectedFeeder g b c (ffFoilAdjacentChart p b c x y)) (s n)

theorem ff_ew_feeder_phase_pair (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) (side : Bool) :
    let p := ffFoilFeederAnchor g
    B p (ffEWFeederPhaseState g b f n c x y)
      (ffDRPRegisterPacket p g side (s (s (ffDRPProtectedAge n)))) =
        x + (if side then -y else y) := by
  dsimp only
  unfold ffEWFeederPhaseState
  rw [← ff_foil_feeder_protected g h b f n c side]
  rw [ff_foil_record_rounds_pair _ g h f (s n),
    ff_foil_feeder_isometry,ffFoilFeederMirror,ff_foil_adjacent_chart_pair]
  cases side <;> simp only [ite_true,ite_false,Bool.false_eq_true,mul_one,mul_neg]

theorem ff_ew_feeder_phase_total (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (x y : F) :
    E (ffFoilFeederAnchor g) (ffEWFeederPhaseState g b f n c x y) = x*x+y*y := by
  rw [← omegaHaarCompletion_pair_self]
  unfold ffEWFeederPhaseState
  rw [ff_foil_record_rounds_pair _ g h f (s n),ff_foil_feeder_isometry,
    ff_foil_adjacent_chart_pair]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_feeder_phase_pair
#print axioms LocalStar.Rootless.ff_ew_feeder_phase_total
