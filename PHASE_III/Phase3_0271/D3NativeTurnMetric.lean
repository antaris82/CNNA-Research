import Phase3_0271.D3AngleMetric
import Phase3_0271.D3PhaseParameter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEAngle CNNA.PaperELag CNNA.PaperECarry CNNA.PaperELagCoding
open CNNA.PaperEWaiting.AngleDefect CNNA.PaperEWaiting.AngleMetric CNNA.PaperEWaiting.PhaseParameter
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperEWaiting.EarlyLocal CNNA.PaperEWaiting.EarlyBox

namespace CNNA.PaperEWaiting.NativeTurnMetric

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem real_cos_inside (j : Child (r248Arity o)) (k : TreeN) : Inside (qconst (C k)) := by
  have hn := phase_unit_actual j k
  obtain ⟨a,b,_,_⟩ := CNNA.PaperFNativeSampling.unit_coord_bounds (phaseX k,phaseY k) hn
  unfold Inside
  rw [eval_const]
  change -(𝟙:F)≤phaseX k ∧ phaseX k≤𝟙
  have z := TreeR.neg_le_neg b
  rw [neg_neg] at z
  exact ⟨z,a⟩

private theorem actual_sine_eq (j : Child (r248Arity o)) (k : TreeN) (t : F)
    (ht : 𝟘≤t) (hs : t*t=phaseY k*phaseY k) : ordinate (qconst (C k))=t := by
  apply r83C_nonneg_square_root_unique _ _ (ord_nonneg _) ht
  rw [ord_square _ (real_cos_inside j k),eval_const,hs]
  have h := phase_unit_actual j k
  change phaseX k*phaseX k+phaseY k*phaseY k=𝟙 at h
  change 𝟙+ -(phaseX k*phaseX k)=phaseY k*phaseY k
  rw [← h,add_right_comm,add_neg_cancel,zero_add]

theorem actual_turn_comparison (j : Child (r248Arity o)) : ∃ M : F, 𝟘<M ∧ ∀ k : TreeN,
    𝟘≤C k →
      ((¬ 𝟘<Y k) → D k≤ -phaseY k ∧ -phaseY k≤M*D k) ∧
      ((𝟘<Y k) → 𝟙+ -D k≤phaseY k ∧ phaseY k≤M*(𝟙+ -D k)) := by
  obtain ⟨c,hc,h⟩ := sine_angle_bound
  let M:=c+c
  have hM:=TreeR.lt_trans hc (above hc)
  refine ⟨M,hM,?_⟩
  intro k hk
  have hx0 := ofQ_le_ofQ hk
  rw [ofQ_zero] at hx0
  have hbound:=h (qconst (C k)) (real_cos_inside j k) (by rw [eval_const]; exact hx0)
  constructor
  · intro hn
    have hy0 : phaseY k≤𝟘 := by
      have y := ofQ_le_ofQ (TOField.le_of_not_lt hn)
      rw [ofQ_zero] at y
      have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt r162SqrtSevenReal_pos) y
      rw [mul_zero,mul_comm] at z
      exact z
    have e := actual_sine_eq j k (-phaseY k) (nneg hy0) (neg_mul_neg _ _)
    obtain ⟨h1,h2⟩ := hbound
    rw [e] at h1 h2
    have u := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h1
    rw [left_distrib,half_split,← negative_half k hn] at u
    have e' : M*D k=c*A (qconst (C k)) := by
      rw [negative_half k hn]
      unfold M
      rw [← mul_assoc,mul_comm (c+c) H,left_distrib,half_split]
    exact ⟨u,by rw [e']; exact h2⟩
  · intro hp
    have hy := ofQ_lt_ofQ hp
    rw [ofQ_zero] at hy
    have hy0 : 𝟘≤phaseY k := TreeR.le_of_lt (TreeR.mul_pos hy r162SqrtSevenReal_pos)
    have e := actual_sine_eq j k (phaseY k) hy0 rfl
    obtain ⟨h1,h2⟩ := hbound
    rw [e] at h1 h2
    have u := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h1
    rw [left_distrib,half_split] at u
    have e' : 𝟙+ -D k=H*A (qconst (C k)) := by
      rw [positive_half k hp,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    refine ⟨e'.symm ▸ u,?_⟩
    rw [e']
    unfold M
    rw [← mul_assoc,mul_comm (c+c) H,left_distrib,half_split]
    exact h2

theorem rotation_shift (k t : TreeN) :
    phaseX (k+t)=rotX (phaseX k) (phaseY k) (phaseX t) (phaseY t) ∧
    phaseY (k+t)=rotY (phaseX k) (phaseY k) (phaseX t) (phaseY t) := by
  have ek : (k+t)+(k+t)=(k+k)+(t+t) := by
    rw [TreeN.add_assoc,TreeN.add_left_comm t k,← TreeN.add_assoc k k,TreeN.add_assoc]
  have h := phase_add (k+k) (t+t)
  constructor
  · unfold phaseX phaseY C Y rotX
    rw [ek]
    change ofQ (abscissa (k+k+(t+t))) = _
    rw [h.1,ofQ_add,ofQ_neg,ofQ_mul,ofQ_mul,ofQ_mul]
    have e : ofQ (CNNA.PaperEWaiting.DoseProfile.Y k)*r162SqrtSevenReal*(ofQ (CNNA.PaperEWaiting.DoseProfile.Y t)*r162SqrtSevenReal) =
        ofQ r162SevenQ*ofQ (CNNA.PaperEWaiting.DoseProfile.Y k)*ofQ (CNNA.PaperEWaiting.DoseProfile.Y t) := by
      rw [mul_mul_mul_comm,r162SqrtSevenReal_square,mul_comm (ofQ r162SevenQ),mul_assoc,mul_comm (ofQ (Y t)) (ofQ r162SevenQ),← mul_assoc]
    -- Match the unfolded Y factors without expensive definitional reduction.
    change ofQ (C k)*ofQ (C t) + -(ofQ r162SevenQ*ofQ (Y k)*ofQ (Y t)) =
      ofQ (C t)*ofQ (C k) + -(ofQ (Y t)*r162SqrtSevenReal*(ofQ (Y k)*r162SqrtSevenReal))
    rw [mul_comm (ofQ (C t)),mul_comm (ofQ (Y t)*r162SqrtSevenReal),e]
  · unfold phaseX phaseY C Y rotY
    rw [ek]
    change ofQ (CNNA.PaperELagCoding.ordinate (k+k+(t+t)))*r162SqrtSevenReal = _
    rw [h.2,ofQ_add,ofQ_mul,ofQ_mul,right_distrib]
    let A:=PE.var o
    let B:=PE.var (s o)
    let C:=PE.var (s (s o))
    let D:=PE.var (s (s (s o)))
    let S:=PE.var (s (s (s (s o))))
    exact polyCheck_sound (lookup [ofQ (abscissa (k+k)),ofQ (CNNA.PaperELagCoding.ordinate (k+k)),ofQ (abscissa (t+t)),ofQ (CNNA.PaperELagCoding.ordinate (t+t)),r162SqrtSevenReal]) (show polyCheck
      ((B*C)*S+(A*D)*S) ((D*S)*A+C*(B*S))=true from by decide +kernel)

end CNNA.PaperEWaiting.NativeTurnMetric
