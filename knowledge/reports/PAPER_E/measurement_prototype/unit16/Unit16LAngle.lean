import Unit16LTangent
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

def alpha (r t c d : F) := r*c + -(t*d)
def beta (r t c d : F) := t*c + r*d
def residual (r : F) := r*(r*r)
def target (r : F) := r84C_sqrtR (𝟙 + -(residual r*residual r))
def cost (r t : F) := alpha r t (target r) (residual r)

theorem frame {r t c d : F} (h : r*r+t*t=𝟙) (k : c*c+d*d=𝟙) :
    let a := alpha r t c d
    let b := beta r t c d
    a*a+b*b=𝟙 ∧ a*c+b*d=r ∧ b*c+ -(a*d) = t ∧ a*r+b*t=c := by
  dsimp only [alpha,beta]
  refine ⟨?_,?_,?_,?_⟩
  · rw [r173Rotation_norm_identity,h,k,mul_one]
  · have e : (r*c + -(t*d))*c + (t*c+r*d)*d = r*(c*c+d*d) :=
      polyCheck_sound (lookup [r,t,c,d]) (show polyCheck
        ((X*W + -(Y*M))*W + (Y*W+X*M)*M) (X*(W*W+M*M)) = true from by decide +kernel)
    rw [e,k,mul_one]
  · have e : (t*c+r*d)*c + -((r*c + -(t*d))*d) = t*(c*c+d*d) :=
      polyCheck_sound (lookup [r,t,c,d]) (show polyCheck
        ((Y*W+X*M)*W + -((X*W + -(Y*M))*M)) (Y*(W*W+M*M)) = true from by decide +kernel)
    rw [e,k,mul_one]
  · have e : (r*c + -(t*d))*r + (t*c+r*d)*t = (r*r+t*t)*c :=
      polyCheck_sound (lookup [r,t,c,d]) (show polyCheck
        ((X*W + -(Y*M))*X + (Y*W+X*M)*Y) ((X*X+Y*Y)*W) = true from by decide +kernel)
    rw [e,h,one_mul]

theorem lower_data {r t : F} (h : r*r+t*t=𝟙) (hr : 𝟘 < r) (ht : 𝟘 < t) :
    target r*target r + residual r*residual r = 𝟙 ∧ 𝟘 < target r ∧ 𝟘 < residual r ∧
    𝟘 < cost r t ∧ 𝟘 < beta r t (target r) (residual r) := by
  have hp := TreeR.mul_pos hr hr
  have hq := TreeR.mul_pos ht ht
  have hn := TreeR.add_lt_add_right (r*r) hq
  rw [zero_add,add_comm (t*t),h] at hn
  have hd : residual r < r := by
    have e := TreeR.mul_lt_mul_of_pos_left hr hn
    rwa [mul_one] at e
  have hu : 𝟘 < residual r := TreeR.mul_pos hr hp
  have hk : residual r*residual r < r*r := by
    have a := TreeR.mul_lt_mul_of_pos_left hu hd
    rw [mul_comm (residual r) r] at a
    exact TreeR.lt_trans a (TreeR.mul_lt_mul_of_pos_left hr hd)
  have he : target r*target r=𝟙+ -(residual r*residual r) :=
    r84C_sqrtR_square _ (TreeR.le_of_lt (gap_pos (TreeR.lt_trans hk hn)))
  have hb : t ≤ target r := by
    apply r67C_le_of_sq_le _ _ (r84C_sqrtR_nonneg _)
    change t*t ≤ target r * target r
    rw [he,← h,add_right_comm]
    have a := TreeR.add_le_add_right (t*t) (TreeR.le_of_lt (diff_pos hk))
    rwa [zero_add] at a
  have ha := TreeR.lt_of_lt_of_le ht hb
  refine ⟨?_,ha,hu,?_,sum_pos (TreeR.mul_pos ht ha) (TreeR.le_of_lt (TreeR.mul_pos hr hu))⟩
  · rw [he,add_assoc,neg_add_cancel,add_zero]
  · apply diff_pos
    have e := TreeR.mul_lt_mul_of_pos_left ht hd
    rw [mul_comm t r] at e
    exact TreeR.lt_of_lt_of_le e (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hr) hb)

end CNNA.PaperEUnit.Limits
