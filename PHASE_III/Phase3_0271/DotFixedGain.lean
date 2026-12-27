import Phase3_0271.DotFractionTape
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation
namespace CNNA.DotActiveDetector
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o

def residualStep (P K X : F) := X + -(P*fraction (K*(X + -P)))

theorem residual_bounds (P K X : F) (hp : 𝟘 ≤ P) :
    X + -P ≤ residualStep P K X ∧ residualStep P K X ≤ X := by
  let f := fraction (K*(X + -P))
  have hl := prod_nonneg hp (fraction_lo (K*(X + -P)))
  have hh := TreeR.mul_le_mul_of_nonneg_left hp (fraction_hi (K*(X + -P)))
  rw [mul_one] at hh
  constructor
  · exact TreeR.add_le_add_left X (TreeR.neg_le_neg hh)
  · have h := TreeR.add_le_add_left X (TreeR.neg_le_neg hl)
    rw [neg_zero,add_zero] at h
    exact h

theorem residual_invariant (P K eps X : F)
    (hp : 𝟘 ≤ P) (hk : 𝟘 ≤ K)
    (hgain : 𝟙 ≤ K*eps) (hx : 𝟘 ≤ X) (hu : X ≤ (P+P)+eps) :
    𝟘 ≤ residualStep P K X ∧ residualStep P K X ≤ P+eps := by
  obtain ⟨hl,hh⟩ := residual_bounds P K X hp
  constructor
  · apply TreeR.le_of_not_lt
    intro h
    have hl' := TreeR.lt_of_le_of_lt hl h
    have hxp := TreeR.le_of_lt hl'
    have hzero := TreeR.mul_le_mul_of_nonneg_left hk hxp
    rw [mul_zero] at hzero
    rw [residualStep,fraction_zero hzero,mul_zero,neg_zero,add_zero] at h
    exact TreeR.not_lt_of_le hx h
  · apply TreeR.le_of_not_lt
    intro h
    have hxp := TreeR.le_of_lt (TreeR.lt_of_lt_of_le h hh)
    have hsub := TreeR.add_le_add_right (-P) hxp
    rw [add_right_comm P eps (-P),add_neg_cancel,zero_add] at hsub
    have hs := TreeR.le_trans hgain (TreeR.mul_le_mul_of_nonneg_left hk hsub)
    rw [residualStep,fraction_one hs,mul_one] at h
    have hupper := TreeR.add_le_add_right (-P) hu
    rw [add_right_comm (P+P) eps (-P),add_assoc P P (-P),add_neg_cancel,add_zero] at hupper
    exact TreeR.not_lt_of_le hupper h

def backlog (p : N) (g : FFLateralSite) (P K : F) (Y : TreeN → F) (t : TreeN) :=
  Y t + -(P*mass p g (walk p g P K Y t))

theorem backlog_step (p : N) (g : FFLateralSite) (P K : F) (Y : TreeN → F) (t : TreeN) :
    backlog p g P K Y (s t) =
       residualStep P K (backlog p g P K Y t + (Y (s t) + -Y t)) := by
  let M := mass p g (walk p g P K Y t)
  have he : Y (s t) + -((M+𝟙)*P) = (Y t + -(P*M) + (Y (s t) + -Y t)) + -P := by
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let P' := PE.var (s (s (s o)))
    let U := PE.one
    exact polyCheck_sound (lookup [Y t,Y (s t),M,P]) (show polyCheck
      (B+ -((C+U)*P')) ((A+ -(P'*C)+(B+ -A))+ -P') = true from by decide +kernel)
  rw [backlog,mass_recurrence]
  change Y (s t) + -(P*(M + fraction (K*(Y (s t) + -((M+𝟙)*P))))) = _
  rw [he,residualStep,backlog]
  change Y (s t) + -(P*(M + fraction (K*((Y t + -(P*M)+(Y (s t) + -Y t)) + -P)))) = _
  let f := fraction (K*((Y t + -(P*M)+(Y (s t) + -Y t)) + -P))
  let A := PE.var o
  let B := PE.var (s o)
  let C := PE.var (s (s o))
  let P' := PE.var (s (s (s o)))
  let V := PE.var (s (s (s (s o))))
  exact polyCheck_sound (lookup [Y t,Y (s t),M,P,f]) (show polyCheck
    (B+ -(P'*(C+V))) (A+ -(P'*C)+(B+ -A)+ -(P'*V)) = true from by decide +kernel)

theorem bounded_backlog (p : N) (g : FFLateralSite) (P K eps : F) (Y : TreeN → F)
    (hp : 𝟘 ≤ P) (hk : 𝟘 ≤ K) (he : 𝟘 ≤ eps) (hgain : 𝟙 ≤ K*eps)
    (hy : Y o = 𝟘) (hstep : ∀ t, 𝟘 ≤ Y (s t) + -Y t ∧ Y (s t) + -Y t ≤ P)
    (t : TreeN) : 𝟘 ≤ backlog p g P K Y t ∧ backlog p g P K Y t ≤ P+eps := by
  induction t with
  | nil =>
    change 𝟘 ≤ Y o + -(P*𝟘) ∧ Y o + -(P*𝟘) ≤ P+eps
    rw [hy,mul_zero,neg_zero,add_zero]
    exact ⟨TreeR.le_refl _,by
      have h := TreeR.add_le_add hp he
      rwa [zero_add] at h⟩
  | cons d t ih =>
    cases d
    change 𝟘 ≤ backlog p g P K Y (s t) ∧ backlog p g P K Y (s t) ≤ P+eps
    rw [backlog_step]
    have h₁ := TreeR.add_le_add ih.1 (hstep t).1
    rw [zero_add] at h₁
    have h₂ := TreeR.add_le_add ih.2 (hstep t).2
    rw [add_right_comm P eps P] at h₂
    exact residual_invariant P K eps _ hp hk hgain h₁ h₂

end CNNA.DotActiveDetector
