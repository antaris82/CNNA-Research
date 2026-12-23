import Unit15Port
import Unit15Resource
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

def receive (v : H p) (a b : F) (n : TreeN) :=
  meter p g n ((scan p g n id ∘ Transport.pre p n) (supply p v a b n 𝟙))

theorem physical_turn (v : H p) (a b : F) (n : TreeN) :
    let q := extract p (U p X Y (plane p (b,a)))
    receive p g v a b n = outcome p g v q.2 q.1 n := by
  dsimp only [receive,Function.comp_apply]
  rw [Transport.pre_supply,read_turn]
  rfl

theorem transfer (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙) (n : TreeN) :
    𝟙 + -receive p g v a b n =
      repeatProduct ((turn a b).1*(turn a b).1) n * (𝟙 + -lamp p g v) := by
  have he := physical_turn p g v a b n
  rw [read_turn] at he
  rw [he]
  exact output p g v hv _ _ ((turn_norm a b).trans h) n

theorem opposite_signs (n : TreeN) :
    receive p g (R p g) O.1 O.2 n = 𝟘 ∧
    𝟙 + -receive p g (R p g) O.1 (-O.2) n = repeatProduct (W*W) n := by
  constructor
  · have he := physical_turn p g (R p g) O.1 O.2 n
    rw [read_turn,destructive] at he
    exact he.trans (dark_control p g n)
  · have ha : O.1*O.1 + -O.2*(-O.2) = 𝟙 := by
      rw [neg_mul,mul_neg,neg_neg,Transport.control_angle]
    rw [transfer p g _ (ready_live p g) _ _ ha,constructive,lamp_ready,neg_zero,add_zero,mul_one]

theorem port_contact (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙) :
    let q := extract p (U p X Y (plane p (b,a)))
    receive p g v a b TreeN.two = lamp p g (contact p g 𝟙 (q.1*q.1) v) := by
  have he := physical_turn p g v a b TreeN.two
  rw [read_turn] at he
  rw [read_turn,he]
  exact two_controls p g v hv _ _ ((turn_norm a b).trans h)

end CNNA.PaperEUnit
