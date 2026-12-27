import Phase3_0270.Calibration

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord

def portScale (r : F) (q : C) : C := (r*q.1,r*q.2)

private theorem turn_scale (r : F) (q : C) (k : TreeN) :
    turn (portScale r q) k = portScale r (turn q k) := by
  dsimp only [turn,portScale,r173RotationMul]
  rw [left_distrib r,left_distrib r,mul_neg,mul_left_comm (z k).1 r,
    mul_left_comm (z k).2 r,mul_left_comm (z k).2 r,mul_left_comm (z k).1 r]

private theorem sample_scale (r : F) (q : C) (i : Bool) :
    sample i (portScale r q) = r*sample i q := by
  cases i <;> rfl

theorem deposit_scale (r : F) (q : C) (i : Bool) (k : TreeN) :
    deposit i (turn (portScale r q) k) = r*r*deposit i (turn q k) := by
  rw [turn_scale,deposit,deposit,sample_scale,mul_mul_mul_comm r,mul_left_comm H]

theorem acc_scale (r : F) (q : C) (i : Bool) (k : TreeN) :
    acc i (portScale r q) k = r*r*acc i q k := by
  induction k with
  | nil => exact (mul_zero _).symm
  | cons h n ih =>
    cases h
    change acc i (portScale r q) n + deposit i (turn (portScale r q) n) =
      r*r*(acc i q n + deposit i (turn q n))
    rw [ih,deposit_scale,left_distrib]

theorem capacity_scale (r : F) (q : C) : capacity (portScale r q) = r*r*capacity q := by
  dsimp only [capacity,portScale,r173RotationNorm]
  rw [mul_mul_mul_comm r,mul_mul_mul_comm r q.2,← left_distrib,mul_left_comm H]

end CNNA.PaperECalibration
