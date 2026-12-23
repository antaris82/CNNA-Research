import Unit15Coupling
import Phase3_0185.GenesisDRPReservoirPhase
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)

open CNNA.PaperEPrototype CNNA.PaperERotor CNNA.PaperFNativeBinary
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
local notation "O" => ffFoilAdjacentCoord o
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => omegaHaarCompletion_responseStep
local notation "W" => ofQ (ffGapAdjacent o)

local notation "M" => ffRecordMixedStep
local notation "G" => omegaHaarCompletion_reminimize
local notation "T" => ffRecordTransverse
local notation "Z₀" => ffFoilAdjacentNormalizer o

def raw (a : F) := a * (-Z₀)

theorem access : TreeN.PathLE apparatus.arity u := TreeN.zero_le u

theorem prepared (a b : F) :
    plane p (b,a) = ffDRPFuelCell p apparatus u o b (raw a) := by
  change A p (S p b (ffLateralOut p apparatus o)) (S p a (omegaHaarSpectralComplex p X Y Z₀
     (ffLateralOut p apparatus o))) = _
  have hx : omegaHaarSpectralComplex p X Y Z₀ (ffLateralOut p apparatus o) =
      S p (-Z₀) (T p apparatus u) := port_native_transverse p apparatus
  rw [hx,omegaHaarCompletion_scale_mul]
  rfl

theorem fuel_state (a b : F) :
    M p apparatus u (plane p (b,a)) =
      ffDRPFuelCell p apparatus u u (turn a b).2 (raw (turn a b).1) := by
  unfold ffRecordMixedStep
  rw [same_port,prepared]
  unfold ffDRPFuelCell
  rw [ff_lateral_limit_add,ff_lateral_limit_scale,ff_lateral_limit_scale,
    (ff_lateral_limit_arrows p apparatus o).2.1,ff_record_foreign_shadow_transport_fixed p apparatus u access]
  rfl

def regional (a b : F) :=
  E p (G p (ffDRPFuelOutput apparatus) (M p apparatus u (plane p (b,a))))

theorem port_energy (a b : F) : regional p a b = (turn a b).2*(turn a b).2 := by
  have he := ff_drp_fuel_output_matches_visible p apparatus u access b (raw a)
  dsimp only at he
  rw [← prepared] at he
  rw [regional,he,fuel_state,ff_drp_fuel_visible_energy p apparatus u u access]

theorem actual_debit (a b : F) :
    let x := plane p (b,a)
    ffDRPFuelReserve p apparatus x + -ffDRPFuelReserve p apparatus (M p apparatus u x) =
    a*a + -((turn a b).1*(turn a b).1) := by
  have he := ff_drp_fuel_release_exact_balance p apparatus u access b (raw a)
  dsimp only at he
  rw [← prepared] at he
  change _ = regional p a b + -(b*b) at he
  rw [port_energy,exchange] at he
  exact he

theorem actual_contact (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙) :
    receive p g v a b TreeN.two = lamp p g (contact p g 𝟙 (regional p a b) v) := by
  have he := port_contact p g v hv a b h
  rw [read_turn] at he
  rw [port_energy]
  exact he

theorem ready_release (a b : F) (h : a*a+b*b=𝟙) :
    receive p g (R p g) a b u = regional p a b := by
  have he := transfer p g _ (ready_live p g) a b h u
  change 𝟙 + -receive p g (R p g) a b u = ((turn a b).1*(turn a b).1*𝟙) * _ at he
  rw [lamp_ready,neg_zero,add_zero,mul_one,mul_one] at he
  have ht := (turn_norm a b).trans h
  rw [← he,add_right_comm,add_assoc] at ht
  rw [port_energy]
  exact add_right_cancel (a := receive p g (R p g) a b u) (b := (turn a b).2*(turn a b).2)
    (c := -receive p g (R p g) a b u) (by rw [add_neg_cancel];exact (add_left_cancel (a:=𝟙) (ht.trans (add_zero _).symm)).symm)

end CNNA.PaperEUnit
