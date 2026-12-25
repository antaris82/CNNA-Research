import LiveDischarge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ContactTreeN (turn denominator recip recip_spec)

namespace CNNA.RadiativeBridge

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "M" => r173RotationMul
set_option maxHeartbeats 350000
set_option maxRecDepth 4096

private theorem real_one_ne_zero : (𝟙 : F) ≠ 𝟘 := by
    intro h
    have hp := TreeR.zero_lt_one (K:=QStar)
    rw [h] at hp
    exact TreeR.lt_irrefl _ hp

private theorem recip_ne (x : F) : recip x ≠ 𝟘 := by
    intro he
    have h := recip_spec x
    rw [he,mul_zero] at h
    exact real_one_ne_zero h.symm

theorem remaining (r k : F) :
    (M (turn k) (r,𝟘)).1 = ((𝟙 + -(k*k))*recip k)*r := by
    change ((𝟙 + -(k*k))*recip k)*r + -(((k+k)*recip k)*𝟘) = _
    rw [mul_zero,neg_zero,add_zero]

theorem terminal_iff (r k : F) (hr : r ≠ 𝟘) :
    (M (turn k) (r,𝟘)).1 = 𝟘 ↔ k*k = 𝟙 := by
    rw [remaining]
    constructor
    · intro he
      have h := TreeR.eq_zero_of_mul_eq_zero_of_ne hr (by rw [mul_comm]; exact he)
      have h' := TreeR.eq_zero_of_mul_eq_zero_of_ne (recip_ne k) (by rw [mul_comm]; exact h)
      have hg := congrArg (fun x : F => x+k*k) h'
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hg
      exact hg.symm
    · intro h
      rw [h,add_neg_cancel,zero_mul,zero_mul]

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "O" => CNNA.Radiative.orbit p c b
local notation "P" => CNNA.LoadedContact.pulse p c

theorem actual_terminal (r u t : F) (hr : r ≠ 𝟘) (d n : TreeN) :
    B p L (O (P r u t d) (s (s d)+n)) = 𝟘 ↔ (u*t)*(u*t) = 𝟙 := by
    rw [CNNA.Radiative.isolate]
    exact terminal_iff r (u*t) hr

theorem fixed_control (r v u a x y : F) (hr : r ≠ 𝟘) (hv : v ≠ 𝟘)
    (d e n m : TreeN)
    (hx : B p L (O (P r u (a*x) d) (s (s d)+n)) = 𝟘)
    (hy : B p L (O (P v u (a*y) e) (s (s e)+m)) = 𝟘) :
    x*x = y*y := by
    have h₁ := (actual_terminal p c b r u (a*x) hr d n).mp hx
    have h₂ := (actual_terminal p c b v u (a*y) hv e m).mp hy
    simp only [← mul_assoc u a] at h₁ h₂
    rw [mul_mul_mul_comm (u*a) x (u*a) x] at h₁
    rw [mul_mul_mul_comm (u*a) y (u*a) y] at h₂
    have hn : (u*a)*(u*a) ≠ 𝟘 := by
      intro h
      rw [h,zero_mul] at h₁
      exact real_one_ne_zero h₁.symm
    exact TreeR.mul_left_cancel_of_ne hn (h₁.trans h₂.symm)

end CNNA.RadiativeBridge
