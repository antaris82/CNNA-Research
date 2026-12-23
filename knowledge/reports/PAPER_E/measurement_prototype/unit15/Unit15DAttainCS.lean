import Unit15DAttainForm
import Unit15Observable
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Detector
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
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "M" => PE.var (s (s (s o)))
local notation "K" => kernel
variable (n : TreeN)

theorem quadratic (x y : Bank p n) (a b : F) :
    𝟘 ≤ a*(a*K p n x x + b*K p n x y) + b*(a*K p n x y + b*K p n y y) := by
  let v := addBank p n (scale p (a,𝟘) n x) (scale p (b,𝟘) n y)
  have e (w : Bank p n) : K p n w v = a*K p n w x + b*K p n w y := by
    dsimp only [v]
    rw [linear,weighted,weighted]
  have h := nonnegative p n v
  rw [e,symmetric p n v x,symmetric p n v y,e,e,symmetric p n y x] at h
  exact h

theorem bad_zero (x y : Bank p n)
    (h : K p n x x * K p n y y < K p n x y * K p n x y) :
    K p n x x = 𝟘 := by
  apply TreeR.le_antisymm _ (nonnegative p n x)
  apply TreeR.le_of_not_lt
  intro hp
  have t := quadratic p n x y (-K p n x y) (K p n x x)
  rw [neg_mul (K p n x y) (K p n x x),mul_comm (K p n x y) (K p n x x),neg_add_cancel,mul_zero,
    zero_add,neg_mul,left_distrib] at t
  have q := TreeR.add_le_add_right (K p n x x * (K p n x y * K p n x y)) t
  rw [zero_add,mul_neg,add_right_comm,neg_add_cancel,zero_add] at q
  exact TreeR.not_lt_of_le q (TreeR.mul_lt_mul_of_pos_left hp h)

theorem cs_bank (x y : Bank p n) :
    K p n x y*K p n x y ≤ K p n x x*K p n y y := by
  apply TreeR.le_of_not_lt
  intro h
  have hx := bad_zero p n x y h
  have hy := bad_zero p n y x (by rw [mul_comm,symmetric p n y x]; exact h)
  rw [hx,zero_mul] at h
  have t := quadratic p n x y (-K p n x y) 𝟙
  rw [hx,hy,mul_zero,mul_zero,zero_add,add_zero,one_mul,one_mul,neg_mul] at t
  have q := TreeR.add_lt_add_right (-(K p n x y*K p n x y)) h
  rw [zero_add,add_neg_cancel] at q
  have w := TreeR.add_lt_add_right (-(K p n x y*K p n x y)) q
  rw [zero_add] at w
  exact TreeR.not_lt_of_le t (TreeR.lt_trans w q)
end CNNA.PaperEUnit.Detector
