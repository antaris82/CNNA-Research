import TimeSelection
import Phase3_0267.RelativeClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ModeClock CNNA.RelativeClock
namespace CNNA.D2TimeModeBridge
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationUnit
local notation "Q" => CNNA.ModeClock.compareRate
local notation "J" => CNNA.ModeClock.current
local notation "T" => CNNA.EarlyInlet.scaledTime

def modeDuration (x : C) (b n : TreeN) : F := Q x * T b n
def futureDuration (x : C) (b n : TreeN) : F := ahead x * T b n
def pastDuration (x : C) (b n : TreeN) : F := behind x * T b n

theorem scheduled_mode_clock
    (x : C) (hu : U x) (p m e τ : F) (he : eigen p m e x) (hm : 𝟘<m)
    (hepos : 𝟘<e) (hτ : 𝟘<τ)
    (n : TreeN → TreeN) (ht : ConvergesTo (fun b => T b (n b)) τ) :
    ∃ d l r : F, 𝟘<d ∧
      ConvergesTo (fun b => modeDuration x b (n b)) d ∧
      ConvergesTo (fun b => futureDuration x b (n b)) l ∧
      ConvergesTo (fun b => pastDuration x b (n b)) r ∧
      e*d=m*τ ∧ l*r=d*d ∧
      ∃ g : ResponseCone.Boost, g.u*d=l ∧ g.v*d=r := by
    obtain ⟨hj,hq,hqpos,g,hgu,hgv⟩ := moving_mode p m e x he hu hm hepos
    let d := Q x*τ
    let l := ahead x*τ
    let r := behind x*τ
    have eA : ahead x=𝟙+J x := by
      rw [(readings x).1]
      change r173RotationNorm x=𝟙 at hu
      rw [hu]
    have eB : behind x=𝟙+ -(J x) := by
      rw [(readings x).2]
      change r173RotationNorm x=𝟙 at hu
      rw [hu]
    refine ⟨d,l,r,TreeR.mul_pos hqpos hτ,?_ ,?_,?_,?_,?_,g,?_,?_⟩
    · exact TreeR.converges_mul (omegaRealConverges_constant _) ht
    · exact TreeR.converges_mul (omegaRealConverges_constant _) ht
    · exact TreeR.converges_mul (omegaRealConverges_constant _) ht
    · unfold d
      rw [← mul_assoc,hq]
    · unfold l r d
      rw [mul_mul_mul_comm (ahead x) τ (behind x),mul_mul_mul_comm (Q x) τ (Q x),null_clock_product]
    · unfold d l
      rw [← mul_assoc,hgu,eA]
    · unfold d r
      rw [← mul_assoc,hgv,eB]

end CNNA.D2TimeModeBridge
