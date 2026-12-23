import Unit15Errors
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Limits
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
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "M" => PE.var (s (s (s o)))
local notation "T" => PE.var (s (s (s (s o))))
local notation "K" => kernel

theorem nn_sum {a b : F} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a+b := by
  have t := TreeR.add_le_add ha hb
  rwa [add_zero] at t

theorem sum_pos {a b : F} (ha : 𝟘 < a) (hb : 𝟘 ≤ b) : 𝟘 < a+b := by
  have t := TreeR.add_le_add_left a hb
  rw [add_zero] at t
  exact TreeR.lt_of_lt_of_le ha t

theorem diff_nn {a b : F} (h : a ≤ b) : 𝟘 ≤ b + -a := by
  have t := TreeR.add_le_add_right (-a) h
  rwa [add_neg_cancel] at t

theorem diff_pos {a b : F} (h : a < b) : 𝟘 < b + -a := by
  have t := TreeR.add_lt_add_right (-a) h
  rwa [add_neg_cancel] at t

theorem by_diff {a b : F} (h : 𝟘 ≤ b + -a) : a ≤ b := by
  have t := TreeR.add_le_add_right a h
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at t

theorem drop_pos {a b : F} (ha : 𝟘 < a) (hm : 𝟘 ≤ a*b) : 𝟘 ≤ b := by
  apply TreeR.le_of_not_lt
  intro h
  have t := TreeR.mul_lt_mul_of_pos_left ha h
  rw [mul_zero] at t
  exact TreeR.not_lt_of_le hm t

theorem young {x y z : F} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) (h : z*z ≤ x*y) :
    z+z ≤ x+y := by
  apply r67C_le_of_sq_le _ _ (nn_sum hx hy)
  have he : x*y + x*y + (x*y+x*y) + (x+ -y)*(x+ -y) = (x+y)*(x+y) :=
    polyCheck_sound (lookup [x,y]) (show polyCheck
      (X*Y+X*Y+(X*Y+X*Y)+(X+ -Y)*(X+ -Y)) ((X+Y)*(X+Y)) = true from by decide +kernel)
  have hh := TreeR.add_le_add h h
  have hs := TreeR.add_le_add (TreeR.add_le_add hh hh) (omegaReal_square_nonneg (x + -y))
  rwa [add_zero,← left_distrib,← right_distrib,he] at hs

theorem tangent_piece {a b c : F} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) (h : c*c ≤ a*b)
    (r t : F) :
    (r*t)*(c+ -(r*t)) + (r*t)*(c+ -(r*t)) ≤
    (t*t)*(a+ -(r*r)) + (r*r)*(b+ -(t*t)) := by
  have hp := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (r*t)) h
  have left : (r*t)*(r*t)*(c*c) = (r*t*c)*(r*t*c) :=
    (mul_mul_mul_comm (r*t) c (r*t) c).symm
  have right : (r*t)*(r*t)*(a*b) = (t*t*a)*(r*r*b) := by
    rw [mul_mul_mul_comm r t r t,mul_comm (r*r),mul_mul_mul_comm (t*t) a (r*r) b]
  rw [left,right] at hp
  have hy := young (r84C_mul_nonneg (omegaReal_square_nonneg t) ha)
    (r84C_mul_nonneg (omegaReal_square_nonneg r) hb) hp
  rw [left_distrib,mul_neg,left_distrib (t*t),left_distrib (r*r),mul_neg,mul_neg,
    mul_mul_mul_comm r t r t,mul_comm (t*t) (r*r)]
  rw [add_add_add_comm,add_add_add_comm (t*t*a)]
  exact TreeR.add_le_add_right _ hy

end CNNA.PaperEUnit.Limits
