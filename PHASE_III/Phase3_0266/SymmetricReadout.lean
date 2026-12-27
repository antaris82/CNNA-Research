import Phase3_0266.Res17Hamilton
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.Radiative
open CNNA.SixArm (Site)

namespace CNNA.SymmetricReadout

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "two" => (𝟙+𝟙 : F)
local notation "four" => (two+two)
local notation "eight" => (four+four)
set_option maxHeartbeats 450000

def pair (g b h k v : F) : F :=
    ((g+h)*v+(b+k))+((g+ -h)*v+(b+ -k))

def contrast (z p m : F) : F := z+z + -(p+m)

def ideal (g b h₀ k₀ h₁ k₁ h₂ k₂ z p m : F) : F :=
    contrast (pair g b h₀ k₀ z) (pair g b h₁ k₁ p) (pair g b h₂ k₂ m)

theorem pair_cancel (g b h k v : F) : pair g b h k v = (g+g)*v+(b+b) := by
    let G := PE.var o
    let B := PE.var (s o)
    let H := PE.var (s (s o))
    let K := PE.var (s (s (s o)))
    let X := PE.var (s (s (s (s o))))
    exact fast_sound (lookup [g,b,h,k,v]) (show fastCheck
        (((G+H)*X+(B+K))+((G+ -H)*X+(B+ -K))) ((G+G)*X+(B+B)) = true from by decide +kernel)

theorem ideal_eq (g b h₀ k₀ h₁ k₁ h₂ k₂ z p m : F) :
    ideal g b h₀ k₀ h₁ k₁ h₂ k₂ z p m = (g+g)*(z+z + -(p+m)) := by
    unfold ideal
    rw [pair_cancel,pair_cancel,pair_cancel]
    let G := PE.var o
    let B := PE.var (s o)
    let Z := PE.var (s (s o))
    let P := PE.var (s (s (s o)))
    let M := PE.var (s (s (s (s o))))
    exact fast_sound (lookup [g,b,z,p,m]) (show fastCheck
        (((G+G)*Z+(B+B))+((G+G)*Z+(B+B))+ -(((G+G)*P+(B+B))+((G+G)*M+(B+B))))
        ((G+G)*(Z+Z + -(P+M))) = true from by decide +kernel)

variable (p : N) (c : Site) (b : TreeN)

local notation "H" => ClockGeometry.graphEnergy p (CNNA.ReserveHamilton.arm c)
local notation "O" => Radiative.orbit p c b
local notation "Q" => LoadedContact.pulse p c

theorem actual_contrast (g a h₀ k₀ h₁ k₁ h₂ k₂ r u t : F) (d n : TreeN) :
    let read := fun v => H (O (Q r u v d) (s (s d)+n))
    ideal g a h₀ k₀ h₁ k₁ h₂ k₂ (read 𝟘) (read t) (read (-t)) =
        (g+g)*(Midpoint.transfer r u t+Midpoint.transfer r u t) := by
    dsimp only
    rw [CNNA.ReserveHamilton.exact_read,CNNA.ReserveHamilton.exact_read,CNNA.ReserveHamilton.exact_read]
    rw [ideal_eq]
    obtain ⟨h0,he,hb⟩ := Midpoint.balance p c b r u t d n
    rw [h0,he,← hb]
    let z := Midpoint.reserve p c b r u d n t
    let x := Midpoint.transfer r u t
    let G := PE.var o
    let Z := PE.var (s o)
    let X := PE.var (s (s o))
    exact fast_sound (lookup [g,z,x]) (show fastCheck
        ((G+G)*((Z+X)+(Z+X)+ -(Z+Z))) ((G+G)*(X+X)) = true from by decide +kernel)

theorem full_contrast (g a h₀ k₀ h₁ k₁ h₂ k₂ r u t : F) (d n : TreeN) (ht : u*t = 𝟙) :
    let read := fun v => H (O (Q r u v d) (s (s d)+n))
    ideal g a h₀ k₀ h₁ k₁ h₂ k₂ (read 𝟘) (read t) (read (-t)) = (g+g)*(r*r+r*r) := by
    dsimp only
    rw [actual_contrast,Midpoint.full _ _ _ ht]

theorem comparator_nonpos (g a h₀ k₀ h₁ k₁ h₂ k₂ z x y : F) (hg : 𝟘 ≤ g)
    (hm : z+z ≤ x+y) : ideal g a h₀ k₀ h₁ k₁ h₂ k₂ z x y ≤ 𝟘 := by
    rw [ideal_eq]
    have hh := TreeR.add_le_add_right (-(x+y)) hm
    rw [add_neg_cancel] at hh
    have hgg := TreeR.add_le_add hg hg
    rw [zero_add] at hgg
    have ht := TreeR.mul_le_mul_of_nonneg_left hgg hh
    rwa [mul_zero] at ht

theorem affine_quadratic_nonpos {W : Type} {join : W → W → W}
    (form : Midpoint.Form W join) (map : V p → W)
    (hj : ∀ x y z, join (join x y) z = join x (join y z))
    (hf : ∀ x y, map (omegaHaarCompletion_add p x y) = join (map x) (map y))
    (offset : W) (g a h₀ k₀ h₁ k₁ h₂ k₂ r u t : F) (d : TreeN) (hg : 𝟘 ≤ g) :
    let read := fun v => Midpoint.quadratic p form map offset (Q r u v d)
    ideal g a h₀ k₀ h₁ k₁ h₂ k₂ (read 𝟘) (read t) (read (-t)) ≤ 𝟘 := by
    dsimp only
    apply comparator_nonpos _ _ _ _ _ _ _ _ _ _ _ hg
    rw [LoadedContact.pulse_zero]
    exact Midpoint.positive_midpoint p form map hj hf offset (LoadedContact.loaded p c r u)
        (ffLateralIn p c.g.second d) t

theorem error_cap (z₁ z₂ p₁ p₂ m₁ m₂ e : F)
    (hz₁ : z₁ ≤ e) (hz₂ : z₂ ≤ e)
    (hp₁ : -p₁ ≤ e) (hp₂ : -p₂ ≤ e) (hm₁ : -m₁ ≤ e) (hm₂ : -m₂ ≤ e) :
    contrast (z₁+z₂) (p₁+p₂) (m₁+m₂) ≤ eight*e := by
    have hh := TreeR.add_le_add (TreeR.add_le_add (TreeR.add_le_add hz₁ hz₂)
        (TreeR.add_le_add hz₁ hz₂))
        (TreeR.add_le_add (TreeR.add_le_add hp₁ hp₂) (TreeR.add_le_add hm₁ hm₂))
    unfold contrast
    rw [neg_add,neg_add,neg_add]
    have he : eight*e = ((e+e)+(e+e))+((e+e)+(e+e)) := by
        let X := PE.var o
        let T := PE.one+PE.one
        let R := T+T
        exact fast_sound (lookup [e]) (show fastCheck ((R+R)*X) (((X+X)+(X+X))+((X+X)+(X+X))) = true from by decide +kernel)
    rw [he]
    exact hh

theorem measured_cap (idealZ idealP idealM z₁ z₂ p₁ p₂ m₁ m₂ e : F)
    (hi : contrast idealZ idealP idealM ≤ 𝟘)
    (hz₁ : z₁ ≤ e) (hz₂ : z₂ ≤ e)
    (hp₁ : -p₁ ≤ e) (hp₂ : -p₂ ≤ e) (hm₁ : -m₁ ≤ e) (hm₂ : -m₂ ≤ e) :
    contrast (idealZ+(z₁+z₂)) (idealP+(p₁+p₂)) (idealM+(m₁+m₂)) ≤ eight*e := by
    let Z := PE.var o
    let P := PE.var (s o)
    let M := PE.var (s (s o))
    let A := PE.var (s (s (s o)))
    let B := PE.var (s (s (s (s o))))
    let C := PE.var (s (s (s (s (s o)))))
    have he : contrast (idealZ+(z₁+z₂)) (idealP+(p₁+p₂)) (idealM+(m₁+m₂)) =
        contrast idealZ idealP idealM + contrast (z₁+z₂) (p₁+p₂) (m₁+m₂) := by
        exact fast_sound (lookup [idealZ,idealP,idealM,z₁+z₂,p₁+p₂,m₁+m₂]) (show fastCheck
            ((Z+A)+(Z+A)+ -((P+B)+(M+C))) ((Z+Z+ -(P+M))+(A+A+ -(B+C))) = true from by decide +kernel)
    rw [he]
    have hh := TreeR.add_le_add hi (error_cap z₁ z₂ p₁ p₂ m₁ m₂ e hz₁ hz₂ hp₁ hp₂ hm₁ hm₂)
    rwa [zero_add] at hh

theorem affine_quadratic_measured_cap {W : Type} {join : W → W → W}
    (form : Midpoint.Form W join) (map : V p → W)
    (hj : ∀ x y z, join (join x y) z = join x (join y z))
    (hf : ∀ x y, map (omegaHaarCompletion_add p x y) = join (map x) (map y))
    (offset : W) (g a h₀ k₀ h₁ k₁ h₂ k₂ r u t : F) (d : TreeN) (hg : 𝟘 ≤ g)
    (z₁ z₂ p₁ p₂ m₁ m₂ e : F) (hz₁ : z₁ ≤ e) (hz₂ : z₂ ≤ e)
    (hp₁ : -p₁ ≤ e) (hp₂ : -p₂ ≤ e) (hm₁ : -m₁ ≤ e) (hm₂ : -m₂ ≤ e) :
    let read := fun v => Midpoint.quadratic p form map offset (Q r u v d)
    contrast (pair g a h₀ k₀ (read 𝟘)+(z₁+z₂))
        (pair g a h₁ k₁ (read t)+(p₁+p₂))
        (pair g a h₂ k₂ (read (-t))+(m₁+m₂)) ≤ eight*e := by
    dsimp only
    exact measured_cap _ _ _ _ _ _ _ _ _ _
        (affine_quadratic_nonpos p c form map hj hf offset g a h₀ k₀ h₁ k₁ h₂ k₂ r u t d hg)
        hz₁ hz₂ hp₁ hp₂ hm₁ hm₂

end CNNA.SymmetricReadout
