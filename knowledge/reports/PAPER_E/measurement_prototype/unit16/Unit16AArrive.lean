import Unit16ADrain
import Unit16AChain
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

def admitField (x : H p) : State p := pack (raw x) (raw (Z p))

def load (x : H p) := transfer r g (admitField x)

theorem withdraw_zero : withdraw r (Z p) = Z p := by
  apply omegaHaarCompletion_pair_ext
  intro w
  rw [omegaHaarCompletion_pair_comm _ w,withdraw,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_neg_left,write_test]
  simp only [dot,takePair,omegaHaarCompletion_pair_zero_left,zero_mul,zero_add,neg_zero,
    omegaHaarCompletion_pair_zero_right]

theorem load_eq (x : H p) :
    load r g x = ((withdraw r x,Z p),supply p (R p g) (takePair r x).1 (takePair r x).2 u 𝟙) := by
  change pack (swap r g (raw x)) (swap r g (raw (Z p))) = _
  rw [exchange,exchange,withdraw_zero]
  have h₀ : takePair r (Z p) = (𝟘,𝟘) := by
    simp only [takePair,omegaHaarCompletion_pair_zero_left]
  rw [h₀]
  change ((withdraw r x,Z p),(S p (takePair r x).1 (R p g),S p 𝟘 (R p g)),
     (S p (takePair r x).2 (R p g),S p 𝟘 (R p g))) =
    ((withdraw r x,Z p),(S p (𝟙*(takePair r x).1) (R p g),Z p),
     (S p (𝟙*(takePair r x).2) (R p g),Z p))
  rw [omegaHaarCompletion_scale_zero,one_mul,one_mul]

theorem arrive (f : TreeN → C) (j : TreeN) :
    (load r g (caught r f (pickup r j))).2 = supply p (R p g) (f j).1 (f j).2 u 𝟙 := by
  rw [load_eq,collected]

theorem consumed (f : TreeN → C) (j : TreeN) :
    let x := caught r f (pickup r j)
    let w := (load r g x).1
    w.2 = Z p ∧ takePair r w.1 = (𝟘,𝟘) ∧ E p w.1 + r173RotationNorm (f j) = E p x := by
  have he := cost r (caught r f (pickup r j))
  rw [collected] at he
  dsimp only
  rw [load_eq]
  exact ⟨rfl,empty r _,he⟩

theorem operated (op : Bank p u → Bank p u) (f : TreeN → C) (j : TreeN) :
    chain r g op (admitField (caught r f (pickup r j))) =
      ((withdraw r (caught r f (pickup r j)),Z p),op (supply p (R p g) (f j).1 (f j).2 u 𝟙)) := by
  change stage op (load r g (caught r f (pickup r j))) = _
  rw [load_eq,collected]
  rfl

end CNNA.PaperEUnit.Arrival
