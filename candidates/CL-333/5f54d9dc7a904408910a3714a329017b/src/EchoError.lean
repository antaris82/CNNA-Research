import EchoReceiver

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperETemporal CNNA.PaperETemporal.ClockRatio CNNA.PaperFNativeBinary
open CNNA.EchoCalibration LocalStar.CNNA27 CNNA.PaperFNativeSampling

namespace CNNA.EchoError

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "a" => ofQ quarterQ
local notation "V" => lagFactor
set_option maxHeartbeats 600000

def Band (x e : F) : Prop := x ≤ e ∧ -x ≤ e

theorem band_neg {x e : F} (h : Band x e) : Band (-x) e := by
  exact ⟨h.2,by rw [neg_neg]; exact h.1⟩

theorem band_add {x y e f : F} (h : Band x e) (j : Band y f) : Band (x+y) (e+f) := by
  exact ⟨TreeR.add_le_add h.1 j.1,by rw [neg_add]; exact TreeR.add_le_add h.2 j.2⟩

theorem band_scale {x e v : F} (h : Band x e) (hv : 𝟘 ≤ v) : Band (v*x) (v*e) := by
  exact ⟨TreeR.mul_le_mul_of_nonneg_left hv h.1,by rw [← mul_neg]; exact TreeR.mul_le_mul_of_nonneg_left hv h.2⟩

theorem band_widen {x e f : F} (h : Band x e) (he : e ≤ f) : Band x f := ⟨TreeR.le_trans h.1 he,TreeR.le_trans h.2 he⟩

private theorem nonneg_product {x y : F} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x*y := by
  have h := TreeR.mul_le_mul_of_nonneg_left hx hy
  rwa [mul_zero] at h

private theorem bound_plus {x e : F} (h : Band x e) : 𝟘 ≤ e+x := by
  have j := TreeR.add_le_add_right x h.2
  rwa [neg_add_cancel] at j

private theorem bound_minus {x e : F} (h : Band x e) : 𝟘 ≤ e + -x := by
  have j := TreeR.add_le_add_right (-x) h.1
  rwa [add_neg_cancel] at j

private theorem double_positive {x : F} (hx : 𝟘 ≤ x+x) : 𝟘 ≤ x := by
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hx
  rw [mul_zero,left_distrib,← right_distrib,c109_half_double,one_mul] at h
  exact h

private theorem product_upper (x y e f : F) (h : Band x e) (j : Band y f) : x*y ≤ e*f := by
  have h₁ := nonneg_product (bound_plus h) (bound_minus j)
  have h₂ := nonneg_product (bound_minus h) (bound_plus j)
  have hs := TreeR.add_le_add h₁ h₂
  rw [add_zero] at hs
  let X := PE.var o
  let Y := PE.var u
  let E := PE.var (s u)
  let F' := PE.var (s (s u))
  have eq : (e+x)*(f + -y)+(e + -x)*(f+y) = (e*f + -(x*y))+(e*f + -(x*y)) :=
    fast_sound (lookup [x,y,e,f]) (show fastCheck ((E+X)*(F' + -Y)+(E + -X)*(F'+Y)) ((E*F' + -(X*Y))+(E*F' + -(X*Y))) = true from by decide +kernel)
  rw [eq] at hs
  have he := TreeR.add_le_add_right (x*y) (double_positive hs)
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at he

theorem band_product {x y e f : F} (h : Band x e) (j : Band y f) : Band (x*y) (e*f) := by
  exact ⟨product_upper _ _ _ _ h j,by rw [← neg_mul]; exact product_upper _ _ _ _ (band_neg h) j⟩

theorem ratio_width_error (I W I' W' ζ ζ' eI eW : F) (h : I = ζ*W) (h' : I'=ζ'*W')
    (hz : 𝟘 ≤ ζ) (hz₁ : ζ ≤ 𝟙) (he : 𝟘 ≤ eW) (hi : Band (I' + -I) eI) (hw : Band (W' + -W) eW) :
    Band (W'*(ζ' + -ζ)) (eI+eW) := by
  have hcomb := band_add hi (band_neg (band_scale hw hz))
  rw [h,h'] at hcomb
  have eq : (ζ'*W'+ -(ζ*W)) + -(ζ*(W' + -W)) = W'*(ζ' + -ζ) := by
    let Z := PE.var o
    let Z' := PE.var u
    let W₀ := PE.var (s u)
    let W₁ := PE.var (s (s u))
    exact fast_sound (lookup [ζ,ζ',W,W']) (show fastCheck ((Z'*W₁+ -(Z*W₀)) + -(Z*(W₁ + -W₀))) (W₁*(Z' + -Z)) = true from by decide +kernel)
  rw [eq] at hcomb
  have hcap := TreeR.mul_le_mul_of_nonneg_left he hz₁
  rw [mul_one,mul_comm eW ζ] at hcap
  exact band_widen hcomb (TreeR.add_le_add_left eI hcap)

theorem ratio_error_normalized (W' ζ ζ' E q : F) (hw : 𝟘 < W') (hE : E = W'*q)
    (h : Band (W'*(ζ' + -ζ)) E) : Band (ζ' + -ζ) q := by
  rw [hE] at h
  refine ⟨TreeR.le_of_not_lt (fun lt => TreeR.not_lt_of_le h.1 (TreeR.mul_lt_mul_of_pos_left hw lt)),?_⟩
  have h2 := h.2
  rw [← mul_neg] at h2
  exact TreeR.le_of_not_lt (fun lt => TreeR.not_lt_of_le h2 (TreeR.mul_lt_mul_of_pos_left hw lt))

private theorem residual_diff (ζ x y x' y' : F) :
    (x' + -(ζ*y')) + -(x + -(ζ*y)) = (x' + -x) + -(ζ*(y' + -y)) := by
  let Z := PE.var o
  let X := PE.var u
  let Y := PE.var (s u)
  let X' := PE.var (s (s u))
  let Y' := PE.var (s (s (s u)))
  exact fast_sound (lookup [ζ,x,y,x',y']) (show fastCheck ((X' + -(Z*Y')) + -(X + -(Z*Y))) ((X' + -X) + -(Z*(Y' + -Y))) = true from by decide +kernel)

theorem signed_error (p : N) (k n m j : TreeN) (ζ ζ' b d t₁ t₂ t₃ t₄ q X' Y' eX eY eζ eD : F)
    (h₀ : 𝟘 < ζ) (h₁ : ζ < 𝟙) (hw : 𝟘 < t₄ + -t₁) (hi : t₃ + -t₂ = ζ*(t₄ + -t₁))
    (hp : 𝟘 ≤ ζ') (hz : Band (ζ + -ζ') eζ) (hd : Band (d*(t₄ + -t₁)) eD)
    (hx : Band (X' + -(contrast p (k+u+u+u) m+b+d*t₃ + -(contrast p (k+u) n+b+d*t₂))) eX)
    (hy : Band (Y' + -(contrast p ((k+u+u)+u+u) m+b+d*t₄ + -(contrast p k n+b+d*t₁))) eY)
    (hf : X' + -(ζ'*Y') = response ζ' q) :
    Band ((𝟙 + -(a*ζ'))*(V*(clockRead p (k+u+u) j + -q))) ((eX+ζ'*eY)+eζ*eD) := by
  have hobs := band_add hx (band_neg (band_scale hy hp))
  rw [← residual_diff] at hobs
  rw [hf] at hobs
  change Band (response ζ' q + -sample p k n m ζ' b d t₁ t₂ t₃ t₄) _ at hobs
  have hdr := band_product hz hd
  rw [← recalibration_residual p k n m j ζ ζ' b d t₁ t₂ t₃ t₄ h₀ h₁ hw hi] at hdr
  have hh := band_add hobs hdr
  rw [add_assoc (response ζ' q),← add_assoc (-sample p k n m ζ' b d t₁ t₂ t₃ t₄),neg_add_cancel,zero_add] at hh
  change Band ((𝟙 + -(a*ζ'))*(V * -q) + -((𝟙 + -(a*ζ'))*(V * -clockRead p (k+u+u) j))) _ at hh
  have poly (c v x y : F) : c*(v * -y) + -(c*(v * -x)) = c*(v*(x + -y)) := by
    let P := PE.var o
    let U := PE.var u
    let X := PE.var (s u)
    let Y := PE.var (s (s u))
    exact fast_sound (lookup [c,v,x,y]) (show fastCheck (P*(U * -Y) + -(P*(U * -X))) (P*(U*(X + -Y))) = true from by decide +kernel)
  rw [poly] at hh
  exact hh

end CNNA.EchoError
