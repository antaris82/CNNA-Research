import Unit16AReal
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

def amount (x : Ports p) : C := ((takePair r x.src).1 + -(takeReady g x).1,
  (takePair r x.src).2 + -(takeReady g x).2)

def swap (x : Ports p) := plusR x (changeBy r g (amount r g x))

theorem change_test (v : C) (x : Ports p) :
    pair (changeBy r g v) x = -dot v (amount r g x) := by
  rw [test_change]
  dsimp only [amount,dot]
  rw [left_distrib,left_distrib,mul_neg,mul_neg,add_add_add_comm,
    ← neg_add,neg_add (_+_) (-_),neg_neg]

theorem test_gate (x y : Ports p) :
    pair (swap r g x) y = pair x y + -dot (amount r g x) (amount r g y) := by
  rw [swap,pair_plus,change_test]

theorem adjoint (x y : Ports p) : pair (swap r g x) y = pair x (swap r g y) := by
  rw [pair_comm x,test_gate,test_gate,pair_comm y,dot_comm]

theorem isometry (x y : Ports p) : pair (swap r g x) (swap r g y) = pair x y := by
  rw [swap,swap,pair_plus,pair_comm x,pair_plus,pair_comm y x,change_test,
    pair_comm (changeBy _ _ _),pair_plus,pair_comm y (changeBy _ _ _),
    change_test,change_pair,dot_comm (amount r g y),add_assoc,
    ← add_assoc (-(dot _ _)),add_assoc (-(dot _ _)),← add_assoc (-(dot _ _)) (dot _ _),
    neg_add_cancel,zero_add,neg_add_cancel,add_zero]

theorem inverse (x : Ports p) : swap r g (swap r g x) = x := by
  apply separate
  intro w
  rw [← adjoint,isometry]

theorem additive (x y : Ports p) : swap r g (plusR x y) = plusR (swap r g x) (swap r g y) := by
  apply separate
  intro w
  rw [← adjoint,pair_comm,pair_plus,pair_comm w,pair_plus,adjoint,adjoint]

theorem homogeneous (x : Ports p) (h : F) : swap r g (scaleR x h) = scaleR (swap r g x) h := by
  apply separate
  intro w
  rw [← adjoint,pair_comm,pair_scale,pair_comm w,pair_scale,adjoint]

end CNNA.PaperEUnit.Arrival
