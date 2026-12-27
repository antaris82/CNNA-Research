import Phase3_0267.ClockDrift

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeSampling LocalStar.Rootless.PortBridge

namespace CNNA.PaperETemporal.ClockRatio

local notation "F" => TreeR QStar
local notation "u" => TreeN.one
local notation "N" => OmegaNode TreeN.zero

private theorem ne_zero (w : F) (hw : 𝟘 < w) : w ≠ 𝟘 := by
  intro e
  rw [e] at hw
  exact TreeR.lt_irrefl _ hw

theorem ordered_widths (ζ i w : F) (hw : 𝟘 < w) (h₀ : 𝟘 < ζ) (h₁ : ζ < 𝟙)
    (hi : i = ζ*w) : 𝟘 < i ∧ i < w := by
  rw [hi]
  have h := TreeR.mul_lt_mul_of_pos_left hw h₁
  rw [mul_one,mul_comm w ζ] at h
  exact ⟨TreeR.mul_pos h₀ hw,h⟩

/-- Cancel the outer width without forming any inverse. -/
theorem normalize_iff (ζ i w a x y r : F) (hw : 𝟘 < w) (hi : i = ζ*w) :
    x + -(ζ*y) = (𝟙 + -(a*ζ))*r ↔
      w*x + -(i*y) = (w + -(a*i))*r := by
  rw [hi]
  have lhs : w*x + -((ζ*w)*y) = w*(x + -(ζ*y)) := by
    rw [left_distrib,mul_neg,mul_comm ζ w,mul_assoc]
  have coeff : w + -(a*(ζ*w)) = w*(𝟙 + -(a*ζ)) := by
    rw [left_distrib,mul_one,mul_neg,← mul_assoc a ζ w,mul_comm (a*ζ) w]
  rw [lhs,coeff,mul_assoc w]
  exact ⟨fun h => congrArg (fun z : F => w*z) h,
    fun h => TreeR.mul_left_cancel_of_ne (ne_zero w hw) h⟩

/-- A common affine change of acquisition coordinates preserves the width
    relation in both directions. It does not impose equal time steps. -/
theorem change_time (t₁ t₂ t₃ t₄ ζ c s : F) (hs : 𝟘 < s) (hw : 𝟘 < t₄ + -t₁) :
    let T := fun t => c + s*t
    𝟘 < T t₄ + -T t₁ ∧
      (T t₃ + -T t₂ = ζ*(T t₄ + -T t₁) ↔ t₃ + -t₂ = ζ*(t₄ + -t₁)) := by
  dsimp only
  have diff (y x : F) : c+s*y + -(c+s*x) = s*(y + -x) := by
    rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add,left_distrib,mul_neg]
  rw [diff,diff t₃ t₂,mul_left_comm ζ s]
  exact ⟨TreeR.mul_pos hs hw, fun h => TreeR.mul_left_cancel_of_ne (ne_zero s hs) h,
    fun h => congrArg (fun z : F => s*z) h⟩

/-- The measured side uses only the four readings and the dimensionless ratio. -/
def residual (ζ x₁ x₂ x₃ x₄ : F) : F :=
  (x₃ + -x₂) + -(ζ*(x₄ + -x₁))

/-- An incorrect ratio leaves a term proportional to the outer difference. -/
theorem residual_error (ζ ζ' x₁ x₂ x₃ x₄ : F) :
    residual ζ' x₁ x₂ x₃ x₄ + -residual ζ x₁ x₂ x₃ x₄ =
      (ζ + -ζ')*(x₄ + -x₁) := by
  unfold residual
  rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,
    right_distrib,neg_mul,add_comm]

private theorem complement_lt {x y : F} (h : x < y) :
    𝟙 + -y < 𝟙 + -x := by
  have hn := TreeR.add_lt_add_right (-x + -y) h
  rw [← add_assoc,add_neg_cancel,zero_add,add_comm (-x) (-y),
    ← add_assoc,add_neg_cancel,zero_add] at hn
  rw [add_comm 𝟙,add_comm 𝟙]
  exact TreeR.add_lt_add_right 𝟙 hn

/-- The factor left by the two widths stays strictly above three quarters. -/
theorem coefficient_margin (ζ : F) (h₁ : ζ < 𝟙) :
    (𝟙 : F) + -ofQ quarterQ < 𝟙 + -(ofQ quarterQ*ζ) := by
  have hq : (𝟘 : F) < ofQ quarterQ := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ quarter_pos
  have h := TreeR.mul_lt_mul_of_pos_left hq h₁
  rw [mul_one] at h
  exact complement_lt h

/-- The prescribed CL-303 phase series, including additive bias and drift. -/
def sample (p : N) (k n m : TreeN) (ζ b d t₁ t₂ t₃ t₄ : F) : F :=
  residual ζ (contrast p k n+b+d*t₁) (contrast p (k+u) n+b+d*t₂)
    (contrast p (k+u+u+u) m+b+d*t₃) (contrast p ((k+u+u)+u+u) m+b+d*t₄)

def response (ζ q : F) : F :=
  let v := ((z (u+u)).2+(z (u+u)).2)+((z (u+u)).2+(z (u+u)).2)
  (𝟙 + -(ofQ quarterQ*ζ))*(v * -q)

theorem coefficient_pos (ζ : F) (h₀ : 𝟘 < ζ) (h₁ : ζ < 𝟙) :
    𝟘 < 𝟙 + -(ofQ quarterQ*ζ) := by
  rw [← outer_factor]
  exact drift_factor_pos ζ 𝟙 h₀ h₁

/-- A signed central clock reading is uniquely determined using only ζ and
    the four contrasts. The coefficients b and d need not be known. -/
theorem normalized_unique (p : N) (k n m j : TreeN) (ζ b d t₁ t₂ t₃ t₄ q : F)
    (h₀ : 𝟘 < ζ) (h₁ : ζ < 𝟙) (hw : 𝟘 < t₄ + -t₁)
    (hi : t₃ + -t₂ = ζ*(t₄ + -t₁)) :
    sample p k n m ζ b d t₁ t₂ t₃ t₄ = response ζ q ↔
      q = clockRead p (k+u+u) j := by
  have h := ordered_widths _ _ _ hw h₀ h₁ hi
  unfold sample residual response
  dsimp only
  rw [← outer_factor,normalize_iff ζ _ _ _ _ _ _ hw hi]
  exact affine_unique p k n m j b d t₁ t₂ t₃ t₄ q h.1 h.2

/-- The same normalized statistic results after changing the time origin,
    the positive unit of time and even both nuisance parameters. -/
theorem sample_invariant (p : N) (k n m : TreeN) (ζ b d t₁ t₂ t₃ t₄ c s b' d' : F)
    (h₀ : 𝟘 < ζ) (h₁ : ζ < 𝟙) (hw : 𝟘 < t₄ + -t₁)
    (hi : t₃ + -t₂ = ζ*(t₄ + -t₁)) (hs : 𝟘 < s) :
    sample p k n m ζ b' d' (c+s*t₁) (c+s*t₂) (c+s*t₃) (c+s*t₄) =
      sample p k n m ζ b d t₁ t₂ t₃ t₄ := by
  have h := change_time t₁ t₂ t₃ t₄ ζ c s hs hw
  let q := clockRead p (k+u+u) n
  have e := (normalized_unique p k n m n ζ b d t₁ t₂ t₃ t₄ q h₀ h₁ hw hi).mpr rfl
  have e' := (normalized_unique p k n m n ζ b' d' _ _ _ _ q h₀ h₁ h.1 (h.2.mpr hi)).mpr rfl
  exact e'.trans e.symm

end CNNA.PaperETemporal.ClockRatio
