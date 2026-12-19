import Phase3_0204.FoilO6EnergyTransportBoundary
import Phase3_0212.CL104Outlet
import Rootless_Global.G495HaarGlobalDirichlet
import Rootless_Global.G0j46RealZeroEnergyRigidity
open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut

def bankSite (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hki : k.idx ≠ g.inlet.idx) : FFLateralSite :=
    { g with out := k, separate := hki }

theorem bank_is_o6_first (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hki : k.idx ≠ g.inlet.idx) :
    X p (bankSite g k hki) o = cl104U p g k := rfl

theorem bank_o6_vacuum (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hki : k.idx ≠ g.inlet.idx) (r : F) (hr : 𝟘 ≤ r) (j : TreeN) :
    let a := bankSite g k hki
    let m := s j
    ffO6WeightedWindow p a (ffO6TaperWeight r m) true m (cl104U p g k) = Z p ∧
    ffO6SymmetricEnergy p a (ffO6TaperWeight r m) m (cl104U p g k) = S p r (cl104U p g k) := by
    change ffO6WeightedWindow p (bankSite g k hki) (ffO6TaperWeight r (s j)) true (s j)
        (X p (bankSite g k hki) o) = Z p ∧
      ffO6SymmetricEnergy p (bankSite g k hki) (ffO6TaperWeight r (s j)) (s j)
        (X p (bankSite g k hki) o) = S p r (X p (bankSite g k hki) o)
    exact ⟨ff_o6_window_lower_first p _ _ _, (ff_o6_energy_endpoint_pair p _ r hr j).1⟩

theorem bank_not_stationary_ray (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (hko : k.idx ≠ g.out.idx)
    (hki : k.idx ≠ g.inlet.idx) (b : TreeN) (c : F) :
    ewBridgeOutletStep p g k b (cl104U p g k) ≠ S p c (cl104U p g k) := by
    intro h
    rw [cl104_step_u p g k hko hki] at h
    have hh := congrArg (B p (X p g (s o))) h
    simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
        cl104_gVU p g k hko, cl104_gVV, mul_zero, mul_one, zero_add] at hh
    exact cl104_beta_ne_zero b hh

theorem bank_vacuum_survival (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (hko : k.idx ≠ g.out.idx)
    (hki : k.idx ≠ g.inlet.idx) (b n : TreeN) :
    let q := P p (ffBufferRead g.node g.arity k) (cl104Orbit p g k b n (cl104U p g k))
    B p q q = cl104Pow (cl104A b) n * cl104Pow (cl104A b) n := by
    dsimp only
    rw [cl104_cut_orbit_u p g k hko hki, omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right, cl104_gUU, mul_one]

end LocalStar.Rootless
