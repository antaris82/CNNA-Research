import Unit16AGate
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

def raw (x : H p) : Ports p := ⟨x,Z p,Z p⟩

def withdraw (x : H p) :=
  A p x (omegaHaarCompletion_neg p (write r (takePair r x)))

theorem exchange (x : H p) :
    swap r g (raw x) = ⟨withdraw r x,S p (takePair r x).1 (R p g),S p (takePair r x).2 (R p g)⟩ := by
  have he : amount r g (raw x) = takePair r x := by
    simp only [amount,raw,takeReady,omegaHaarCompletion_pair_zero_right,mul_zero,
      neg_zero,add_zero]
  rw [swap,he]
  dsimp only [plusR,changeBy,raw,withdraw]
  rw [omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]

theorem empty (x : H p) : takePair r (withdraw r x) = (𝟘,𝟘) := by
  have he := read_write r (takePair r x)
  rw [withdraw]
  dsimp only [takePair]
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_left,
    show B p (write r (B p x (first r),B p x (second r))) (first r) = B p x (first r) from congrArg Prod.fst he,
    show B p (write r (B p x (first r),B p x (second r))) (second r) = B p x (second r) from congrArg Prod.snd he,
    add_neg_cancel,add_neg_cancel]

theorem untouched (x y : H p) (h : takePair r y = (𝟘,𝟘)) :
    B p (withdraw r x) y = B p x y := by
  rw [withdraw,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_neg_left,write_test,h]
  change _ + -(_*𝟘 + _*𝟘) = _
  rw [mul_zero,mul_zero,zero_add,neg_zero,add_zero]

theorem removed (x y : H p) :
    B p (withdraw r x) (withdraw r y) + dot (takePair r x) (takePair r y) = B p x y := by
  rw [untouched _ _ _ (empty r y),omegaHaarCompletion_pair_comm _ x,withdraw,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_neg_left,write_test,dot_comm,
    add_assoc,neg_add_cancel,add_zero,omegaHaarCompletion_pair_comm]

theorem cost (x : H p) :
    E p (withdraw r x) + r173RotationNorm (takePair r x) = E p x := by
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self p x]
  exact removed r x x

end CNNA.PaperEUnit.Arrival
