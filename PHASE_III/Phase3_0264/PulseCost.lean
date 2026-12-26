import Phase3_0264.LiveDischarge
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ContactTreeN

namespace CNNA.PulseCost

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "two" => (𝟙+𝟙 : F)

private theorem sq_gap (u t : F) :
    (u+ -t)*(u+ -t) = (u*u+t*t)+ -(u*t+u*t) := by
    let U := PE.var o
    let T := PE.var (s o)
    exact fast_sound (lookup [u,t]) (show fastCheck
        ((U+ -T)*(U+ -T)) ((U*U+T*T)+ -(U*T+U*T)) = true from by decide +kernel)

theorem signed_budget (u t h : F) (hh : h ≤ u*t) : h+h ≤ u*u+t*t := by
    have h₀ := omegaReal_square_nonneg (u+ -t)
    rw [sq_gap] at h₀
    have h₁ : u*t+u*t ≤ u*u+t*t := by
        rw [TreeR.le_def]
        rw [TreeR.le_def] at h₀
        rwa [neg_zero,add_zero] at h₀
    exact TreeR.le_trans (TreeR.add_le_add hh hh) h₁

theorem negative_budget (u t h : F) (hh : h ≤ -(u*t)) : h+h ≤ u*u+t*t := by
    have hi := signed_budget u (-t) h (by rwa [mul_neg])
    rwa [neg_mul_neg] at hi

theorem matched_budget (u t : F) (h : u*t = 𝟙) : two ≤ u*u+t*t := by
    apply signed_budget u t 𝟙
    rw [h]
    exact TreeR.le_refl _

theorem matched_attains : (𝟙 : F)*𝟙 = 𝟙 ∧ (𝟙 : F)*𝟙+𝟙*𝟙=two := by
    rw [one_mul]
    exact ⟨rfl,rfl⟩

theorem cross_factor (x a : F) :
    x*(𝟙+a)*(𝟙+a)+ -(a*(𝟙+x)*(𝟙+x)) = (x+ -a)*(𝟙+ -(a*x)) := by
    let X := PE.var o
    let A := PE.var (s o)
    exact fast_sound (lookup [x,a]) (show fastCheck
      (X*(PE.one+A)*(PE.one+A)+ -(A*(PE.one+X)*(PE.one+X)))
      ((X+ -A)*(PE.one+ -(A*X))) = true from by decide +kernel)

theorem transfer_scaled (k : F) :
    ((turn k).2*(turn k).2)*(denominator k*denominator k) = (k+k)*(k+k) := by
    unfold turn
    dsimp only
    have h : ((k+k)*recip k)*((k+k)*recip k)*(denominator k*denominator k) =
        ((k+k)*(k+k))*((denominator k*recip k)*(denominator k*recip k)) := by
        let K := PE.var o
        let R := PE.var (s o)
        let D := PE.var (s (s o))
        exact fast_sound (lookup [k,recip k,denominator k]) (show fastCheck
          (((K+K)*R)*((K+K)*R)*(D*D))
          (((K+K)*(K+K))*((D*R)*(D*R))) = true from by decide +kernel)
    rw [h,recip_spec,one_mul,mul_one]

theorem transfer_cross (k h : F) :
    ((turn k).2*(turn k).2)*(denominator k*denominator k)*(denominator h*denominator h) +
      -(((turn h).2*(turn h).2)*(denominator h*denominator h)*(denominator k*denominator k)) =
    (two*two)*((k*k+ -(h*h))*(𝟙+ -((h*h)*(k*k)))) := by
    rw [transfer_scaled,transfer_scaled,denominator,denominator]
    let K := PE.var o
    let H := PE.var (s o)
    let T := PE.one+PE.one
    let DK := PE.one+K*K
    let DH := PE.one+H*H
    exact fast_sound (lookup [k,h]) (show fastCheck
        ((K+K)*(K+K)*(DH*DH)+ -((H+H)*(H+H)*(DK*DK)))
        ((T*T)*((K*K+ -(H*H))*(PE.one+ -((H*H)*(K*K))))) = true from by decide +kernel)

theorem preparation_cost (p : OmegaNode o) (c : CNNA.SixArm.Site) (b d n : TreeN)
    (r u t : F) (ht : u*t = 𝟙) :
    r*r+two ≤ omegaHaarCompletion_energy p (CNNA.Radiative.orbit p c b (CNNA.LoadedContact.pulse p c r u t d) n) := by
    rw [(CNNA.Radiative.autonomous_release p c b r u t ht d).2.1 n,add_assoc]
    exact TreeR.add_le_add_left _ (matched_budget u t ht)

end CNNA.PulseCost
