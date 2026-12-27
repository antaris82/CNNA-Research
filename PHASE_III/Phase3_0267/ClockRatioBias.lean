import Phase3_0267.ClockRatio

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.PaperFNativeBinary CNNA.PaperFNativeSampling LocalStar.Rootless.PortBridge

namespace CNNA.PaperETemporal.ClockRatio

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "a" => ofQ quarterQ
set_option maxHeartbeats 500000

def lagFactor : F :=
  ((z (u+u)).2+(z (u+u)).2)+((z (u+u)).2+(z (u+u)).2)

theorem lagFactor_ne : lagFactor ≠ 𝟘 := by
  let v := (z (u+u)).2+(z (u+u)).2
  have hv : v ≠ 𝟘 := observable_lag o
  intro e
  change v+v = 𝟘 at e
  have h := congrArg (fun x : F => x*c109Half) e
  change (v+v)*c109Half = 𝟘*c109Half at h
  rw [right_distrib,← left_distrib,c109_half_double,mul_one,zero_mul] at h
  exact hv h

private theorem rearrange (x y z : F) : x + -y = (x + -z) + -(y + -z) := by
  let px := PE.var o
  let py := PE.var (s o)
  let pz := PE.var (s (s o))
  exact fast_sound (lookup [x,y,z]) (show fastCheck (px + -py)
    ((px + -pz) + -(py + -pz)) = true from by decide +kernel)

private theorem response_poly (c v q ζ ζ' : F) :
    (𝟙 + -(c*ζ'))*(v * -q) + -((𝟙 + -(c*ζ))*(v * -q)) =
      (ζ + -ζ')*(c*(v * -q)) := by
  let pc := PE.var o
  let pv := PE.var (s o)
  let pq := PE.var (s (s o))
  let pz := PE.var (s (s (s o)))
  let pw := PE.var (s (s (s (s o))))
  exact fast_sound (lookup [c,v,q,ζ,ζ']) (show fastCheck
    ((PE.one + -(pc*pw))*(pv * -pq) + -((PE.one + -(pc*pz))*(pv * -pq)))
    ((pz + -pw)*(pc*(pv * -pq))) = true from by decide +kernel)

theorem outer_measured (p : N) (k n m j : TreeN) (b d t₁ t₄ : F) :
    contrast p ((k+u+u)+u+u) m+b+d*t₄ + -(contrast p k n+b+d*t₁) =
      a*(lagFactor * -clockRead p (k+u+u) j)+d*(t₄ + -t₁) := by
  have offset (v w b d t q : F) :
      v+b+d*t + -(w+b+d*q) = (v + -w)+d*(t + -q) := by
    rw [neg_add,neg_add,add_add_add_comm,← mul_neg,← left_distrib,
        add_add_add_comm v b (-w) (-b),add_neg_cancel,add_zero]
  rw [offset,symmetric_double p k n m j,outer_factor,symmetric_lag p (k+u) u n m j]
  rfl

theorem recalibration_residual (p : N) (k n m j : TreeN)
    (ζ ζ' b d t₁ t₂ t₃ t₄ : F)
    (h₀ : 𝟘 < ζ) (h₁ : ζ < 𝟙) (hw : 𝟘 < t₄ + -t₁)
    (hi : t₃ + -t₂ = ζ*(t₄ + -t₁)) :
    sample p k n m ζ' b d t₁ t₂ t₃ t₄ + -response ζ' (clockRead p (k+u+u) j) =
        (ζ + -ζ')*(d*(t₄ + -t₁)) := by
  let q := clockRead p (k+u+u) j
  have ht := (normalized_unique p k n m j ζ b d t₁ t₂ t₃ t₄ q h₀ h₁ hw hi).mpr rfl
  have hr := residual_error ζ ζ'
      (contrast p k n+b+d*t₁) (contrast p (k+u) n+b+d*t₂)
      (contrast p (k+u+u+u) m+b+d*t₃) (contrast p ((k+u+u)+u+u) m+b+d*t₄)
  change sample p k n m ζ' b d t₁ t₂ t₃ t₄ + -sample p k n m ζ b d t₁ t₂ t₃ t₄ =
      (ζ + -ζ')*(contrast p ((k+u+u)+u+u) m+b+d*t₄ + -(contrast p k n+b+d*t₁)) at hr
  rw [ht,outer_measured p k n m j b d t₁ t₄] at hr
  have hd : response ζ' q + -response ζ q = (ζ + -ζ')*(a*(lagFactor * -q)) :=
    response_poly a lagFactor q ζ ζ'
  change _ + -response ζ' q = _
  rw [rearrange _ _ (response ζ q),hr,hd,left_distrib,add_comm ((ζ + -ζ')*(a*(lagFactor * -q))),
      add_assoc,add_neg_cancel,add_zero]

theorem fitted_bias (p : N) (k n m j : TreeN)
    (ζ ζ' b d t₁ t₂ t₃ t₄ q : F)
    (h₀ : 𝟘 < ζ) (h₁ : ζ < 𝟙) (hw : 𝟘 < t₄ + -t₁)
    (hi : t₃ + -t₂ = ζ*(t₄ + -t₁))
    (hf : sample p k n m ζ' b d t₁ t₂ t₃ t₄ = response ζ' q) :
    (𝟙 + -(a*ζ'))*(lagFactor*(clockRead p (k+u+u) j + -q)) =
      (ζ + -ζ')*(d*(t₄ + -t₁)) := by
  have h := recalibration_residual p k n m j ζ ζ' b d t₁ t₂ t₃ t₄ h₀ h₁ hw hi
  rw [hf] at h
  change (𝟙 + -(a*ζ'))*(lagFactor * -q) +
      -((𝟙 + -(a*ζ'))*(lagFactor * -clockRead p (k+u+u) j)) = _ at h
  have poly (c v x y : F) : c*(v * -y) + -(c*(v * -x)) = c*(v*(x + -y)) := by
    let pc := PE.var o
    let pv := PE.var (s o)
    let px := PE.var (s (s o))
    let py := PE.var (s (s (s o)))
    exact fast_sound (lookup [c,v,x,y]) (show fastCheck
      (pc*(pv * -py) + -(pc*(pv * -px))) (pc*(pv*(px + -py))) = true from by decide +kernel)
  rw [poly] at h
  exact h

theorem drift_free_recalibration (p : N) (k n m j : TreeN)
    (ζ ζ' b t₁ t₂ t₃ t₄ q : F)
    (h₀ : 𝟘 < ζ) (h₁ : ζ < 𝟙) (hw : 𝟘 < t₄ + -t₁)
    (hi : t₃ + -t₂ = ζ*(t₄ + -t₁)) (h₀' : 𝟘 < ζ') (h₁' : ζ' < 𝟙) :
    sample p k n m ζ' b 𝟘 t₁ t₂ t₃ t₄ = response ζ' q ↔ q = clockRead p (k+u+u) j := by
  have hpos := coefficient_pos ζ' h₀' h₁'
  have hne : (𝟙 + -(a*ζ')) ≠ 𝟘 := by
    intro e
    rw [e] at hpos
    exact TreeR.lt_irrefl _ hpos
  constructor
  · intro h
    have hb := fitted_bias p k n m j ζ ζ' b 𝟘 t₁ t₂ t₃ t₄ q h₀ h₁ hw hi h
    rw [zero_mul,mul_zero] at hb
    have hc := TreeR.mul_left_cancel_of_ne hne (hb.trans (mul_zero _).symm)
    have hd := TreeR.mul_left_cancel_of_ne lagFactor_ne (hc.trans (mul_zero _).symm)
    have he := congrArg (fun x : F => x+q) hd
    rw [add_assoc,neg_add_cancel,add_zero,zero_add] at he
    exact he.symm
  · intro h
    rw [h]
    have hd := recalibration_residual p k n m j ζ ζ' b 𝟘 t₁ t₂ t₃ t₄ h₀ h₁ hw hi
    rw [zero_mul,mul_zero] at hd
    have he := congrArg (fun x : F => x+response ζ' (clockRead p (k+u+u) j)) hd
    rw [add_assoc,neg_add_cancel,add_zero,zero_add] at he
    exact he

end CNNA.PaperETemporal.ClockRatio
