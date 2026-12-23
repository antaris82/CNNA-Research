import Unit15DAttainCS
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

def imag (x y : Bank p n) := J*(form p n x y).2

def onto (d x : Bank p n) :=
    scale p (K p n d x,imag p n d x) n d

def residual (d x : Bank p n) :=
    addBank p n x (scale p (-𝟙,𝟘) n (onto p n d x))

theorem im_zero (d : Bank p n) : (form p n d d).2 = 𝟘 := by
  induction n with
  | nil => exact externalHermitian_self_imag p d
  | cons h n ih =>
    change (form p n d.1 d.1).2 + (form p n d.2 d.2).2 = 𝟘
    rw [ih,ih,zero_add]

theorem onto_pair (d x y : Bank p n) :
    K p n x (onto p n d y) =
      K p n d x * K p n d y + imag p n d x * imag p n d y := by
  unfold onto kernel imag
  rw [complex_scale,symmetry p n x d]
  simp only [r173RotationMul,r173RotationInv,mul_neg,neg_neg,left_distrib]
  rw [mul_left_comm J (J*_ ),mul_left_comm J (J*_),mul_comm (J*(form p n d y).1),
    mul_comm (J*(form p n d y).2)]

theorem compressed (d : Bank p n) (hd : K p n d d = 𝟙) (x : Bank p n) :
    K p n d (onto p n d x) = K p n d x ∧ imag p n d (onto p n d x) = imag p n d x := by
  constructor
  · rw [onto_pair,hd,one_mul,imag,im_zero,mul_zero,zero_mul,add_zero]
  · have hs : J*(form p n d d).1 = 𝟙 := hd
    unfold onto imag
    rw [complex_scale]
    simp only [r173RotationMul,im_zero,mul_zero,add_zero]
    rw [mul_left_comm,hs,mul_one]

theorem onto_kernel (d : Bank p n) (hd : K p n d d = 𝟙) (x y : Bank p n) :
    K p n (onto p n d x) (onto p n d y) = K p n x (onto p n d y) := by
  rw [onto_pair,(compressed p n d hd x).1,(compressed p n d hd x).2,onto_pair]

theorem orthogonal (d : Bank p n) (hd : K p n d d = 𝟙) (x y : Bank p n) :
    K p n (onto p n d x) (residual p n d y) = 𝟘 := by
  unfold residual
  rw [linear,weighted,neg_mul,one_mul,onto_kernel p n d hd,
     symmetric p n (onto p n d x) y,onto_pair,onto_pair,
     mul_comm (K p n d y),mul_comm (imag p n d y),add_neg_cancel]

def accepted (d x y : Bank p n) := K p n (residual p n d x) (residual p n d y)
def rejected (d x y : Bank p n) := K p n (onto p n d x) (onto p n d y)

theorem realize (d : Bank p n) (hd : K p n d d = 𝟙) :
    Channels p n (accepted p n d) (rejected p n d) := by
  refine ⟨?_,fun x y => cs_bank p n _ _,fun x y => cs_bank p n _ _⟩
  intro x y
  have he (z : Bank p n) : K p n z (residual p n d x) =
      K p n z x + -(K p n z (onto p n d x)) := by
    rw [residual,linear,weighted,neg_mul,one_mul]
  rw [accepted,rejected,symmetric p n (residual p n d x),he,
    symmetric p n (residual p n d y) (onto p n d x),orthogonal p n d hd,neg_zero,add_zero,
    symmetric p n (residual p n d y),onto_kernel p n d hd,residual,
    linear,weighted,neg_mul,one_mul,add_assoc,neg_add_cancel,add_zero]
end CNNA.PaperEUnit.Detector
