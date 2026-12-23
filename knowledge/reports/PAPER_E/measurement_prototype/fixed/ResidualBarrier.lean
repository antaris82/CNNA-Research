import DotFixedGain
import TrackingTape
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
namespace CNNA.PaperEBarrier
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem same_law (z : F) : fraction z = yield z := rfl

private theorem clamp_upper {z : F} (h : 𝟘 ≤ z) : response z ≤ z := by
  apply TreeR.le_of_not_lt
  intro hl
  have ha := TreeR.le_of_lt (TreeR.lt_of_lt_of_le hl (response_hi z))
  have he : response z = z := r84C_clampR_fixed 𝟙 TOField.zero_le_one z h ha
  rw [he] at hl
  exact TreeR.not_lt_of_le (TreeR.le_refl _) hl

private theorem square_bound (x : F) :
    𝟙 ≤ (x+(𝟙+ -x)*(𝟙+ -x))+(x+(𝟙+ -x)*(𝟙+ -x)) := by
  have h := TreeR.add_le_add (c109_mul_self_nonneg x) (c109_mul_self_nonneg (𝟙+ -x))
  rw [zero_add] at h
  have u := TreeR.add_le_add_left (𝟙:F) h
  rw [add_zero] at u
  let X := PE.var o
  let R := (PE.one + -X)*(PE.one + -X)
  have he : 𝟙 + (x*x+(𝟙+ -x)*(𝟙+ -x)) =
      (x+(𝟙+ -x)*(𝟙+ -x))+(x+(𝟙+ -x)*(𝟙+ -x)) :=
    polyCheck_sound (lookup [x]) (show polyCheck
      (PE.one + (X*X+R)) ((X+R)+(X+R)) = true from by decide +kernel)
  rwa [← he]

private theorem residual_eq (P K X : F) :
    K*residualStep P K X =
    K*(X + -P) + (K*P)*(reserve (K*(X + -P))*reserve (K*(X + -P))) := by
  have t := fraction_complement (K*(X + -P))
  have hh := congrArg (fun y : F => -(fraction (K*(X + -P))) + y) t
  change -fraction (K*(X + -P)) + (fraction (K*(X + -P)) + _) = _ at hh
  rw [← add_assoc,neg_add_cancel,zero_add] at hh
  rw [hh]
  let a := PE.var o
  let b := PE.var (s o)
  let c := PE.var (s (s o))
  let d := PE.var (s (s (s o)))
  unfold residualStep
  exact polyCheck_sound (lookup [P,K,X,fraction (K*(X + -P))]) (show polyCheck
    (b*(c+ -(a*d))) (b*(c+ -a)+(b*a)*(-d+PE.one)) = true from by decide +kernel)

def Above (b K X : F) := b ≤ K*X + K*X

theorem persistent {P K X b : F} (hg : 𝟙 ≤ K*P) (hb : b ≤ 𝟙)
    (hx : Above b K X) : Above b K (residualStep P K X) := by
  unfold Above at *
  apply TreeR.le_of_not_lt
  intro hl
  let z := K*(X + -P)
  have hz : (𝟘:F) ≤ z := by
    apply TreeR.le_of_not_lt
    intro hn
    rw [residualStep,fraction_zero (TreeR.le_of_lt hn),mul_zero,neg_zero,add_zero] at hl
    exact TreeR.not_lt_of_le hx hl
  have hs := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg (reserve z)) hg
  rw [mul_one,mul_comm _ (K*P)] at hs
  have hy : response z + reserve z * reserve z ≤ K*residualStep P K X := by
    rw [residual_eq]
    exact TreeR.add_le_add (clamp_upper hz) hs
  exact TreeR.not_lt_of_le (TreeR.le_trans hb (TreeR.le_trans (square_bound (response z))
    (TreeR.add_le_add hy hy))) hl

theorem suffix (p : N) (g : FFLateralSite) {P K b : F} (Y : TreeN → F)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hb : b ≤ 𝟙)
    (hy : ∀ t, 𝟘 ≤ Y (s t) + -Y t) (u : TreeN)
    (hu : Above b K (backlog p g P K Y u)) (n : TreeN) :
    Above b K (backlog p g P K Y (u+n)) := by
  induction n with
  | nil => change Above b K (backlog p g P K Y (u+o))
           rwa [TreeN.add_zero]
  | cons d n ih =>
    cases d
    change Above b K (backlog p g P K Y (u+s n))
    rw [TreeN.add_succ,backlog_step]
    apply persistent hg hb
    have h := TreeR.add_le_add_left (backlog p g P K Y (u+n)) (hy (u+n))
    rw [add_zero] at h
    have hm := TreeR.mul_le_mul_of_nonneg_left hk h
    exact TreeR.le_trans ih (TreeR.add_le_add hm hm)

end CNNA.PaperEBarrier
