import JointEchoPair
import ClockRatioBias
import Live14Omega

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEFront CNNA.PaperERadar CNNA.PaperEPadding CNNA.PaperESpace
open CNNA.PaperEClock (Setup)
open CNNA.PaperETemporal CNNA.PaperETemporal.ClockRatio
open CNNA.PaperFNativeBinary CNNA.PaperFNativeSampling LocalStar.Rootless.PortBridge
open CNNA.PaperELive CNNA.PaperELink CNNA.PaperETrigger CNNA.PaperEPrototype CNNA.PaperESource

namespace CNNA.EchoCalibration

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "num" => (TreeR.natR : TreeN → F)
local notation "a" => ofQ quarterQ
local notation "V" => lagFactor
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def stamp (c σ : F) (t : TreeN) : F := c+σ*num t

theorem stamp_difference (c σ : F) (t v : TreeN) : stamp c σ (t+v) + -stamp c σ t = σ*num v := by
  rw [stamp,stamp,natR_add,left_distrib,← add_assoc,add_comm (c+σ*num t) (σ*num v),add_assoc,add_neg_cancel,add_zero]

theorem positive_count {n : TreeN} (hn : n ≠ o) : 𝟘 < num n := by
  have h : num u ≤ num n := (TreeR.natR_le_iff u n).1 (TreeN.succ_le_of_lt (TreeN.pos_of_ne_zero hn))
  rw [natR_one] at h
  exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one h

private theorem nz {x : F} (h : 𝟘 < x) : x ≠ 𝟘 := fun e => TreeR.lt_irrefl _ (e ▸ h)

def echoCount {p : N} (r : Setup p) (i : Bool) := CNNA.PaperERadar.distance r i+CNNA.PaperERadar.distance r i

theorem common_tick {p : N} (r : Setup p) (c c' σ σ' : F) (i j : Bool) (start start' : TreeN)
    (hi : CNNA.PaperERadar.distance r i ≠ o) (hj : CNNA.PaperERadar.distance r j ≠ o) :
    let x := stamp c σ (start+echoCount r i) + -stamp c σ start
    let y := stamp c' σ' (start'+echoCount r j) + -stamp c' σ' start'
    num (echoCount r j)*x = num (echoCount r i)*y ↔ σ=σ' := by
  dsimp only
  rw [stamp_difference,stamp_difference]
  have fact (x y z : F) : y*(z*x) = (x*y)*z := by
    rw [mul_left_comm y z,mul_comm y x,mul_comm z]
  rw [fact,fact,mul_comm (num (echoCount r j)) (num (echoCount r i))]
  have he (k : Bool) (hk : CNNA.PaperERadar.distance r k ≠ o) : 𝟘 < num (echoCount r k) :=
    positive_count (fun e => hk (TreeN.eq_zero_of_add_eq_zero_right e))
  exact ⟨TreeR.mul_left_cancel_of_ne (nz (TreeR.mul_pos (he i hi) (he j hj))),fun h => by rw [h]⟩

private theorem affine_difference (c σ x y : F) : (c+σ*x) + -(c+σ*y) = σ*(x + -y) := by
  rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add,left_distrib,mul_neg]

theorem ratio_unique_from_stamps (c σ t₁ t₂ t₃ t₄ ζ ζ' : F) (hs : 𝟘 < σ) (hw : 𝟘 < t₄ + -t₁)
    (h : t₃ + -t₂ = ζ*(t₄ + -t₁)) :
    (c+σ*t₃) + -(c+σ*t₂) = ζ'*((c+σ*t₄) + -(c+σ*t₁)) ↔ ζ'=ζ := by
  have e := (change_time t₁ t₂ t₃ t₄ ζ' c σ hs hw).2
  dsimp only at e
  rw [e,h]
  constructor
  · intro h'
    apply TreeR.mul_left_cancel_of_ne (nz hw)
    rw [mul_comm _ ζ',mul_comm _ ζ]
    exact h'.symm
  · intro h'
    rw [h']

theorem signed_from_stamps (p : N) (k n m j : TreeN) (c σ ζ b d t₁ t₂ t₃ t₄ q : F)
    (hs : 𝟘 < σ) (hw : 𝟘 < t₄ + -t₁) (h₀ : 𝟘 < ζ) (h₁ : ζ < 𝟙)
    (h : (c+σ*t₃) + -(c+σ*t₂) = ζ*((c+σ*t₄) + -(c+σ*t₁))) :
    sample p k n m ζ b d t₁ t₂ t₃ t₄ = response ζ q ↔ q = clockRead p (k+u+u) j := by
  exact normalized_unique p k n m j ζ b d t₁ t₂ t₃ t₄ q h₀ h₁ hw ((change_time t₁ t₂ t₃ t₄ ζ c σ hs hw).2.mp h)

theorem ratio_free_read (p : N) (k n m j : TreeN) (c σ b d t₁ t₂ t₃ t₄ q : F)
    (hs : 𝟘 < σ) (hi : 𝟘 < t₃ + -t₂) (hw : t₃ + -t₂ < t₄ + -t₁) :
    let I := (c+σ*t₃) + -(c+σ*t₂)
    let W := (c+σ*t₄) + -(c+σ*t₁)
    let X := contrast p (k+u+u+u) m+b+d*t₃ + -(contrast p (k+u) n+b+d*t₂)
    let Y := contrast p ((k+u+u)+u+u) m+b+d*t₄ + -(contrast p k n+b+d*t₁)
    W*X + -(I*Y) = (W + -(a*I))*(V * -q) ↔ q = clockRead p (k+u+u) j := by
  dsimp only
  rw [affine_difference,affine_difference]
  have left (σ w i x y : F) : (σ*w)*x + -((σ*i)*y) = σ*(w*x + -(i*y)) := by
    rw [left_distrib,mul_neg,← mul_assoc,← mul_assoc]
  have factorRight (σ w i α v q : F) : (σ*w + -(α*(σ*i)))*(v * -q) = σ*((w + -(α*i))*(v * -q)) := by
    rw [mul_left_comm α σ,← mul_neg,← left_distrib,mul_assoc]
  rw [left,factorRight]
  constructor
  · intro h
    have e := TreeR.mul_left_cancel_of_ne (nz hs) h
    rw [← outer_factor] at e
    exact (affine_unique p k n m j b d t₁ t₂ t₃ t₄ q hi hw).mp e
  · intro h
    have e := (affine_unique p k n m j b d t₁ t₂ t₃ t₄ q hi hw).mpr h
    rw [outer_factor] at e
    exact congrArg (fun x : F => σ*x) e

end CNNA.EchoCalibration
