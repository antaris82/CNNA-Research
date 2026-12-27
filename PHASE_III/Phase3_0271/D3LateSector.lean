import Phase3_0271.D3LateLocal

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag CNNA.PaperECarry
open CNNA.PaperELagCoding CNNA.PaperEAngle CNNA.PaperEWaiting.DoseProfile
open CNNA.PaperEWaiting.PhaseParameter CNNA.PaperEWaiting.ActualIntervals
open CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.LateLocal
open CNNA.PaperEWaiting.PhaseArc
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.LateSector

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "S" => r162SqrtSevenReal

private theorem turn_radius (r : F) (hr : 𝟘 < r) : ∃ q : Q, q < 𝟙 ∧
    𝟘 < ofQ q ∧ ∀ x y : F, x*x+y*y=𝟙 → ofQ q < x → x ≤ 𝟙 →
      ∀ t : F, t*t=y*y → t ≤ H*r := by
  have hR := TreeR.mul_pos c109_half_pos hr
  let R := H*r
  obtain ⟨d,hd,hd1,hdR⟩ := smaller (TreeR.zero_lt_one (K:=Q)) (TreeR.mul_pos c109_half_pos (TreeR.mul_pos hR hR))
  have hl : 𝟙+ -d < (𝟙:F) := by
    have h := TreeR.add_lt_add_right (-d) hd
    rw [zero_add,add_neg_cancel] at h
    have t := TreeR.add_lt_add_right 𝟙 h
    rwa [add_comm (-d) 𝟙,zero_add] at t
  obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between hl
  have hq0 := TreeR.lt_trans (gap_pos hd1) hq
  have hq1 : q < 𝟙 := by
    rcases TOField.lt_or_le q 𝟙 with z|z
    · exact z
    · have v := ofQ_le_ofQ z
      rw [ofQ_one] at v
      exact False.elim (TreeR.not_lt_of_le v hq')
  refine ⟨q,hq1,hq0,?_⟩
  intro x y hn hx hxu t ht
  have h1 := TreeR.lt_trans hq hx
  have h2 := TreeR.add_lt_add_right (-x) h1
  rw [add_neg_cancel,add_right_comm] at h2
  have h3 := TreeR.add_lt_add_right d h2
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at h3
  have hdif := TreeR.add_le_add_right (-x) hxu
  rw [add_neg_cancel] at hdif
  have hprod := TreeR.mul_le_mul_of_nonneg_left hdif (TreeR.add_le_add_left 𝟙 hxu)
  have fact : ((𝟙:F)+ -x)*(𝟙+x)=y*y := by
    let X := PE.var o
    let U := PE.one
    have v := polyCheck_sound (lookup [x]) (show polyCheck ((U+ -X)*(U+X)) (U+ -(X*X))=true from by decide +kernel)
    change (𝟙+ -x)*(𝟙+x)=𝟙+ -(x*x) at v
    rw [v,← hn,add_right_comm,add_neg_cancel,zero_add]
  rw [fact,left_distrib,mul_one] at hprod
  have h4a := TreeR.add_lt_add_right (𝟙 + -x) h3
  have h4b := TreeR.add_le_add_left d (TreeR.le_of_lt h3)
  have h4 := TreeR.lt_of_lt_of_le h4a h4b
  have h5 := TreeR.lt_of_le_of_lt hprod h4
  have h6a := TreeR.add_lt_add_right d hdR
  have h6b := TreeR.add_le_add_left (H*(H*r*(H*r))) (TreeR.le_of_lt hdR)
  have h6 := TreeR.lt_of_lt_of_le h6a h6b
  rw [← right_distrib,c109_half_double,one_mul] at h6
  exact r67C_le_of_sq_le t R (TreeR.le_of_lt hR) (by rw [ht]; exact TreeR.le_of_lt (TreeR.lt_trans h5 h6))

private theorem positive_inward (i : Bool) (n : TreeN) (q : Q)
    (h : if i then D (block true n) < H*A (qconst q) else 𝟙 + -(H*A (qconst q)) < D (block true n)) :
    ofQ q < phaseX (block true n) ∧ 𝟘 < inward i (phaseY (block true n)) := by
  let k := block true n
  cases i
  · have z := close_positive_turn k (r:=q) h
    have hy := ofQ_lt_ofQ z.1
    rw [ofQ_zero] at hy
    exact ⟨ofQ_lt_ofQ z.2,TreeR.mul_pos hy r162SqrtSevenReal_pos⟩
  · have z := close_negative_turn k (r:=q) h
    have hk : k+k ≠ o := by
      intro e
      have hh := TreeN.eq_zero_of_add_eq_zero_left e
      change s (n+n) = o at hh
      cases hh
    have hne : Y k ≠ 𝟘 := ord_nonzero (k+k) hk
    have hy : Y k < 𝟘 := TOField.lt_of_le_of_ne (TOField.le_of_not_lt z.1) hne
    have hy' := ofQ_lt_ofQ hy
    rw [ofQ_zero] at hy'
    have hn := TreeR.add_lt_add_right (-(ofQ (Y k))) hy'
    rw [add_neg_cancel,zero_add] at hn
    refine ⟨ofQ_lt_ofQ z.2,?_⟩
    change 𝟘 < -(ofQ (Y k)*S)
    rw [← neg_mul]
    exact TreeR.mul_pos hn r162SqrtSevenReal_pos

theorem actual_late_sector (j : Child (r248Arity o)) (i : Bool) (ε : F) (he : 𝟘 < ε) :
    ∃ θ : F, 𝟘 < θ ∧ θ < 𝟙 ∧ ∀ n : TreeN,
      (if i then D (block true n) < θ else 𝟙 + -θ < D (block true n)) →
      starts i false (block true n)=true ∧
      𝟘 < excess i false (block true n) ∧ excess i false (block true n) < ε := by
  obtain ⟨r,hr,hlocal⟩ := small_neighborhood i ε he
  obtain ⟨q,hq,hq0,hturn⟩ := turn_radius r hr
  let θ := H*A (qconst q)
  have hA := cosine.pos (qconst q) (by rw [eval_const,← ofQ_one]; exact ofQ_lt_ofQ hq)
  have hθ : 𝟘 < θ := TreeR.mul_pos c109_half_pos hA
  have hθ' : θ ≤ H := by
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (CNNA.PaperEAngle.range (qconst q)).2
    rwa [mul_one] at h
  have hun : H < (𝟙:F) := by
    rw [← halfR_agree,← ofQ_one]
    exact ofQ_lt_ofQ ff_ew_half_facts.2.2
  refine ⟨θ,hθ,TreeR.lt_of_le_of_lt hθ' hun,?_⟩
  intro n h
  let k := block true n
  obtain ⟨hx,ht⟩ := positive_inward i n q h
  have hn := phase_unit_actual j k
  have hx0 := TreeR.le_of_lt (TreeR.lt_trans hq0 hx)
  have hx1 := (CNNA.PaperFNativeSampling.unit_coord_bounds (phaseX k,phaseY k) hn).1
  have hsq : inward i (phaseY k)*inward i (phaseY k)=phaseY k*phaseY k := by
    cases i
    · rfl
    · change (-phaseY k)*(-phaseY k)=_
      rw [neg_mul_neg]
  have ht' := TreeR.lt_of_le_of_lt (hturn _ _ hn hx hx1 _ hsq) (half_smaller hr)
  obtain ⟨⟨hp,hpe,hp1⟩,hl,hu⟩ := hlocal _ _ hx0 hx1 hn ht ht'
  have hpost : 𝟙 < profile i 𝟙 𝟙 (phaseX k) (phaseY k) ∧ profile i 𝟙 𝟙 (phaseX k) (phaseY k)<𝟙+𝟙 := by
    unfold excessProfile at hp hp1
    have h1 := TreeR.add_lt_add_right 𝟙 hp
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at h1
    have h2 := TreeR.add_lt_add_right 𝟙 hp1
    rw [add_assoc,neg_add_cancel,add_zero] at h2
    exact ⟨h1,h2⟩
  obtain ⟨hs,heq⟩ := late_profile_start j i n ⟨TreeR.le_of_lt hl,hu⟩ hpost
  change excess i false k = excessProfile i (phaseX k) (phaseY k) at heq
  exact ⟨hs,heq.symm ▸ hp,heq.symm ▸ hpe⟩

end CNNA.PaperEWaiting.LateSector
