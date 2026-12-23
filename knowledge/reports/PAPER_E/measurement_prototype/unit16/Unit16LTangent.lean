import Unit16LYoung
import Unit16LLoad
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

private theorem tangent_sum (a b c d t w : F) :
    (b*d)*(c*c*t + a*a*w) + (a*c)*(d*d*(-t) + b*b*(-w)) =
      (b*c + -(a*d))*(c*d*t + -(a*b*w)) := by
  let v := PE.var (s (s (s (s (s o)))))
  exact polyCheck_sound (lookup [a,b,c,d,t,w]) (show polyCheck
    ((Y*M)*(W*W*T + X*X*v) + (X*W)*(M*M*(-T) + Y*Y*(-v)))
    ((Y*W + -(X*M))*(W*M*T + -(X*Y*v))) = true from by decide +kernel)

private theorem tangent_cancel (k r v : F) :
    k*(r*v + r*v) + r*(k*(-v) + k*(-v)) = 𝟘 := by
  rw [← left_distrib,← left_distrib,← neg_add,mul_neg,mul_neg,mul_left_comm r,add_neg_cancel]

private theorem residual_diff {a b c d : F} (h : a+b = c+d) :
    b+ -d = -(a+ -c) := by
  rw [neg_add,neg_neg]
  apply add_left_cancel (a := a)
  rw [← add_assoc,← add_assoc,h,add_assoc,add_neg_cancel,add_zero,add_neg_cancel,zero_add]

theorem tangent {p : N} {n : TreeN} {x y : Bank p n} {lit rest : Bank p n → Bank p n → F}
    (h : Channels p n lit rest)
    (hx : K p n x x = 𝟙) (hy : K p n y y = 𝟙)
    (ha : 𝟘 ≤ lit x x) (hb : 𝟘 ≤ rest x x) (hc : 𝟘 ≤ lit y y) (hd : 𝟘 ≤ rest y y)
    (a b c d : F)
    (hn₁ : a*a + b*b = 𝟙) (hn₂ : c*c + d*d = 𝟙)
    (ho : K p n x y = a*c+b*d)
    (h₁ : 𝟘 ≤ a*c) (h₂ : 𝟘 ≤ b*d) (h₃ : 𝟘 < b*c+ -(a*d)) :
    a*b*(lit y y+ -(c*c)) ≤ c*d*(lit x x + -(a*a)) := by
  have hr := tangent_piece ha hc (h.yes x y) a c
  have ht := tangent_piece hb hd (h.no x y) b d
  have hf := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left h₂ hr)
    (TreeR.mul_le_mul_of_nonneg_left h₁ ht)
  have ex := residual_diff (((h.split x x).trans hx).trans hn₁.symm)
  have ey := residual_diff (((h.split y y).trans hy).trans hn₂.symm)
  have ez := residual_diff ((h.split x y).trans ho)
  rw [ex,ey,ez,tangent_cancel,tangent_sum] at hf
  exact by_diff (drop_pos h₃ hf)

theorem at_least {p : N} {n : TreeN} {x y : Bank p n} {lit rest : Bank p n → Bank p n → F}
    (h : Channels p n lit rest)
    (hx : K p n x x = 𝟙) (hy : K p n y y = 𝟙)
    (ha : 𝟘 ≤ lit x x) (hb : 𝟘 ≤ rest x x) (hc : 𝟘 ≤ lit y y) (hd : 𝟘 ≤ rest y y)
    (a b c d : F)
    (hn₁ : a*a + b*b = 𝟙) (hn₂ : c*c + d*d = 𝟙)
    (ho : K p n x y = a*c+b*d)
    (pa : 𝟘 ≤ a) (pb : 𝟘 ≤ b) (pc : 𝟘 < c) (pd : 𝟘 < d) (det : 𝟘 < b*c+ -(a*d))
    (goal : c*c ≤ lit y y) :
    a*a ≤ lit x x := by
  have ht := tangent h hx hy ha hb hc hd a b c d hn₁ hn₂ ho
    (r84C_mul_nonneg pa (TreeR.le_of_lt pc)) (r84C_mul_nonneg pb (TreeR.le_of_lt pd)) det
  exact by_diff (drop_pos (TreeR.mul_pos pc pd)
    (TreeR.le_trans (r84C_mul_nonneg (r84C_mul_nonneg pa pb) (diff_nn goal)) ht))

end CNNA.PaperEUnit.Limits
