import Unit15Optimal
import Live14Omega
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.PaperERadar
namespace CNNA.PaperEUnit.Arrival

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
local notation "J" => c109Half
local notation "X" => ffLateralOut
local notation "readAt" => CNNA.PaperECapture.read
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p) (g : FFLateralSite)

def first := X p r.c.g.first (s (distance r false))

def second := X p r.c.g.second (s (distance r true))

def takePair (x : H p) : C := (B p x (first r), B p x (second r))

def write (a : C) := r169Frame p (first r) (second r) a.1 a.2

def dot (a b : C) := a.1*b.1 + a.2*b.2

theorem read_write (a : C) : takePair r (write r a) = a := by
  simp only [takePair,write,first,second,r169Frame_pair_left,cl104_gVV,SixArm.xy,SixArm.yx,
    mul_zero,mul_one,zero_add,add_zero]

theorem write_test (a : C) (y : H p) : B p (write r a) y = dot a (takePair r y) := by
  rw [write,r169Frame_pair_left,omegaHaarCompletion_pair_comm _ (first r),
    omegaHaarCompletion_pair_comm _ (second r)]
  rfl

theorem dot_comm (a b : C) : dot a b = dot b a := by
  rw [dot,dot,mul_comm a.1,mul_comm a.2]

def pickup (j : TreeN) := s (distance r true + j) + distance r false

theorem again (j : TreeN) :
    pickup r j = s (distance r false + j) + distance r true := by
  rw [pickup,TreeN.succ_add,TreeN.succ_add,TreeN.add_comm (distance r true) j,
    TreeN.add_comm (distance r false) j,TreeN.add_assoc,TreeN.add_assoc,
    TreeN.add_comm (distance r true)]

theorem collected (f : TreeN → C) (j : TreeN) :
    takePair r (caught r f (pickup r j)) = f j := by
  apply Prod.ext
  · change readAt p r.c true (distance r false) (caught r f (s (distance r true + j) + distance r false)) = _
    rw [signed_history,flown]
    rfl
  · rw [again]
    change readAt p r.c false (distance r true) (caught r f (s (distance r false + j) + distance r true)) = _
    rw [signed_history,flown]
    rfl

end CNNA.PaperEUnit.Arrival
