import Phase3_0200.FoilNativeFlow

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "F" => TreeR QStar

def ffFoilEnergyTap (p : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (m : TreeN) (x y : F) : F :=
    let u := (ffFoilAdjacentRead p b c
        (omegaHaarCompletion_responseIterate p (r249Base p b)
            (r249Deep p b (TreeN.succ b) [c]) m (ffFoilAdjacentChart p b c x y))).1
    u * u

theorem ff_foil_energy_tap_expanded (p : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (m : TreeN) (x y : F) :
    let k := r240Powers (ffFoilAdjacentCoord b) m
    let u := k.1 * x
    let v := -(k.2 * y)
    ffFoilEnergyTap p b c m x y = (u*u + u*v) + (u*v + v*v) := by
    dsimp only [ffFoilEnergyTap]
    rw [ff_foil_adjacent_actual_read]
    let k := r240Powers (ffFoilAdjacentCoord b) m
    let u := k.1 * x
    let v := -(k.2 * y)
    change (u + v) * (u + v) = (u*u + u*v) + (u*v + v*v)
    rw [right_distrib, left_distrib, left_distrib, mul_comm v u]

theorem ff_foil_energy_tap_zero (p : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (x y : F) :
    ffFoilEnergyTap p b c TreeN.zero x y = x*x := by
    unfold ffFoilEnergyTap
    rw [ff_foil_adjacent_actual_read]
    change (𝟙*x + -(𝟘*y)) * (𝟙*x + -(𝟘*y)) = _
    rw [one_mul, zero_mul, neg_zero, add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_energy_tap_expanded
#print axioms LocalStar.Rootless.ff_foil_energy_tap_zero
