import Rootless_Global.G723HaarJumpGradientGeometry

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def r187JumpShellMass (q k : TreeN) : QStar :=
  (natCast q + -𝟙) * omegaSectorCylinderWeight q (TreeN.succ k)

def r187CriticalShellMoment (q k : TreeN) : QStar :=
  r164PrefixKernelMagnitude q k * (omegaSectorCylinderWeight q k * r187JumpShellMass q k)

theorem r187CriticalKernel_weight_square (q k : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    ((natCast q + 𝟙)*r164PrefixKernelMagnitude q k) *
      (omegaSectorCylinderWeight q k * omegaSectorCylinderWeight q k) =
    (natCast q + -𝟙)*(natCast q + omegaSectorCylinderWeight q k * omegaSectorCylinderWeight q k) := by
  let Q : QStar := natCast q
  let C := omegaWordLevelCount q k
  let W := omegaSectorCylinderWeight q k
  have hc : C*W=𝟙 := TField.mul_inv_cancel' (ne_zero_of_pos (omegaCylinderLevelCount_pos q k hq))
  have hcc : (C*C)*(W*W)=𝟙 := by
    rw [mul_mul_mul_comm C C W W,hc,one_mul]
  rw [r164PrefixKernel_closed]
  change ((Q + -𝟙)*(Q*(C*C)+𝟙))*(W*W) = _
  rw [mul_assoc,right_distrib (Q*(C*C)) 𝟙 (W*W),one_mul,mul_assoc Q (C*C) (W*W),hcc,mul_one]

theorem r187CriticalShell_scaled (q k : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    (natCast q+𝟙)*(natCast q*r187CriticalShellMoment q k) =
      ((natCast q + -𝟙)*(natCast q + -𝟙)) *
        (natCast q + omegaSectorCylinderWeight q k * omegaSectorCylinderWeight q k) := by
  let Q : QStar := natCast q
  let W := omegaSectorCylinderWeight q k
  let V := omegaSectorCylinderWeight q (TreeN.succ k)
  let J := r164PrefixKernelMagnitude q k
  have h : Q*V = W := omegaSectorCylinderWeight_step q hq k
  unfold r187CriticalShellMoment r187JumpShellMass
  change (Q+𝟙)*(Q*(J*(W*((Q + -𝟙)*V)))) = _
  rw [mul_left_comm Q J (W*((Q + -𝟙)*V)),mul_left_comm Q W ((Q + -𝟙)*V),mul_left_comm Q (Q + -𝟙) V,h]
  calc
    (Q+𝟙)*(J*(W*((Q + -𝟙)*W))) = (Q + -𝟙)*(((Q+𝟙)*J)*(W*W)) := by
      rw [mul_left_comm W (Q + -𝟙) W,mul_left_comm J (Q + -𝟙) (W*W),
        mul_left_comm (Q+𝟙) (Q + -𝟙) (J*(W*W)),← mul_assoc (Q+𝟙) J (W*W)]
    _ = _ := by
      rw [show ((Q+𝟙)*J)*(W*W) = (Q + -𝟙)*(Q+W*W) from r187CriticalKernel_weight_square q k hq,← mul_assoc]

def r187CriticalShellScaledSum (q : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => r187CriticalShellScaledSum q n + (natCast q+𝟙)*(natCast q*r187CriticalShellMoment q n)

theorem r187CriticalShell_scaled_lower (q k : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    ((natCast q + -𝟙)*(natCast q + -𝟙))*natCast q ≤ (natCast q+𝟙)*(natCast q*r187CriticalShellMoment q k) := by
  rw [r187CriticalShell_scaled q k hq]
  exact mul_le_mul_of_nonneg_left (mul_self_nonneg _) (le_add_of_nonneg_right (mul_self_nonneg _))

theorem r187CriticalShell_sum_lower (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    natCast n * (((natCast q + -𝟙)*(natCast q + -𝟙))*natCast q) ≤ r187CriticalShellScaledSum q n := by
  induction n with
  | nil =>
    change (𝟘 : QStar)*_ ≤ 𝟘
    rw [zero_mul]
    exact le_refl _
  | cons c n ih =>
    change (natCast (c::n) : QStar)*_ ≤ r187CriticalShellScaledSum q n + (natCast q+𝟙)*(natCast q*r187CriticalShellMoment q n)
    rw [natCast_cons,right_distrib,one_mul,add_comm (((natCast q + -𝟙)*(natCast q + -𝟙))*natCast q)]
    exact add_le_add ih (r187CriticalShell_scaled_lower q n hq)

end Rootless
end LocalStar
