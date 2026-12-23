import Unit15TRotateLayer
import ConcreteRun
import Phase3_0212.C109Trace
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Transport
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
local notation "M" => r169Frame

open LocalStar.Rootless.PortBridge
local notation "O" => ffFoilAdjacentCoord o

theorem control_angle : O.1*O.1 + O.2*O.2 = 𝟙 := c109_coord_unit o apparatus.out

def pre : (n : TreeN) → Bank p n → Bank p n
  | [] => id
  | _::n => cross p O.1 O.2 n ∘ both p n (pre n)

def unpre : (n : TreeN) → Bank p n → Bank p n
  | [] => id
  | _::n => both p n (unpre n) ∘ cross p O.1 (-O.2) n

theorem pre_iso (n : TreeN) : Iso p n (pre p n) (unpre p n) := by
    induction n with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    | cons h n ih =>
        cases h
        exact cascade_iso (cross_iso p O.1 O.2 control_angle n) (both_iso p ih)

theorem pre_supply (v : H p) (a b : F) (n : TreeN) (d : F) :
    pre p n (supply p v a b n d) =
      supply p v (O.1*a+O.2*b) (O.1*b + -(O.2*a)) n d := by
    induction n generalizing d with
    | nil => rfl
    | cons h n ih =>
        cases h
        change cross p O.1 O.2 n (both p n (pre p n) (supply p v a b (s n) d)) = _
        dsimp only [cross,both,supply,TreeN.succ,UnaryPath.extend]
        rw [ih,ih,stripe_supply,stripe_supply,neg_mul,mul_left_comm O.1 d,
           mul_left_comm O.2 d,mul_left_comm O.1 d b,mul_left_comm O.2 d a,
           left_distrib d,left_distrib d,mul_neg]

theorem pre_scan (n : TreeN) :
    Iso p n (scan p g n id ∘ pre p n) (unpre p n ∘ recover p g n id) :=
    cascade_iso (unitary p g n) (pre_iso p n)

end CNNA.PaperEUnit.Transport
