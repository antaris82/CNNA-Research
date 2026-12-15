import Phase3_0200.FoilNativeFlow
import Phase3_0191.GenesisFoilCellMixing
import Phase3_0174.GenesisPairedLateralEntry

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "o" => TreeN.zero

def ewBridgeOutletCell (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (b : TreeN) (x : H p) : H p :=
  ffFoilCellReflect p g.node g.arity k g.out o o
    (ffFoilAdjacentCoord b).2 (-(ffFoilAdjacentCoord b).1)
    (ffFoilCellReflect p g.node g.arity k g.out o o 𝟘 𝟙 x)

def ewBridgeOutletStep (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (b : TreeN) (x : H p) : H p :=
  ffLateralLimit p g false (ewBridgeOutletCell p g k b x)

theorem ew_bridge_coord_unit (b : TreeN) (i : Child (r248Arity b)) :
    r173RotationUnit (ffFoilAdjacentCoord b) := by
  unfold ffFoilAdjacentCoord
  exact r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes b i)

theorem ew_bridge_outlet_pair (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (hk : k ≠ g.out)
    (b : TreeN) (i : Child (r248Arity b)) (x y : H p) :
    B p (ewBridgeOutletStep p g k b x) (ewBridgeOutletStep p g k b y) =
      B p x y := by
  have hn : (ffFoilAdjacentCoord b).2*(ffFoilAdjacentCoord b).2+
      (-(ffFoilAdjacentCoord b).1)*(-(ffFoilAdjacentCoord b).1)=𝟙 := by
    rw [neg_mul,mul_neg,neg_neg,add_comm]
    exact ew_bridge_coord_unit b i
  have h0 : (𝟘 : F)*𝟘+𝟙*𝟙=𝟙 := by
    rw [zero_mul,one_mul,zero_add]
  unfold ewBridgeOutletStep ewBridgeOutletCell
  rw [ff_lateral_limit_pair,
    ff_foil_cell_reflect_pair p g.node g.arity k g.out hk o o _ _ hn,
    ff_foil_cell_reflect_pair p g.node g.arity k g.out hk o o 𝟘 𝟙 h0]

theorem ew_bridge_outlet_old_slot (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (hk : k ≠ g.out)
    (b j : TreeN) (hj : j ≠ o) :
    ewBridgeOutletStep p g k b (ffLateralOut p g j) =
      ffLateralOut p g (TreeN.succ j) := by
  have hu : B p (ffBufferMode p g.node g.arity (ffBufferWord g.arity k o))
      (ffLateralOut p g j)=𝟘 :=
    ff_buffer_arms_orthogonal p g.node g.arity k g.out hk o j
  have hv : B p (ffBufferMode p g.node g.arity (ffBufferWord g.arity g.out o))
      (ffLateralOut p g j)=𝟘 :=
    (ff_buffer_arm_gram p g.node g.arity g.out).2 o j (fun h => hj h.symm)
  unfold ewBridgeOutletStep ewBridgeOutletCell
  rw [ff_foil_cell_reflect_spectator p g.node g.arity k g.out o o 𝟘 𝟙 _ hu hv,
    ff_foil_cell_reflect_spectator p g.node g.arity k g.out o o _ _ _ hu hv]
  exact (ff_lateral_limit_arrows p g j).2.1

end LocalStar.Rootless
