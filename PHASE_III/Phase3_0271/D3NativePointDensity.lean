import Phase3_0271.D3TranslatedArc
import Phase3_0271.D3ActualWaitingMean

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEAngle CNNA.PaperELag
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.PhaseParameter
open CNNA.PaperEWaiting.AngleStrict CNNA.PaperEWaiting.EarlyInterior CNNA.PaperEWaiting.EarlyBox
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.EarlyProfile CNNA.PaperEWaiting.ActualCross
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.ActualCode CNNA.PaperEPrototype.ReturnStep

open CNNA.PaperEWaiting.EarlySector CNNA.PaperEWaiting.TranslatedArc CNNA.PaperEWaiting.ActualWaitingMean CNNA.PaperELag
namespace CNNA.PaperEWaiting.NativePointDensity

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem rev_lt {a b : F} (h : a < b) : -b < -a := by
  have t := TreeR.add_lt_add_right (-b) h
  rw [add_neg_cancel] at t
  have z := TreeR.add_lt_add_right (-a) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

private theorem real_inside (x y : F) (h : x*x+y*y=𝟙) (hy : RApart y 𝟘) : -(𝟙:F)<x ∧ x<𝟙 := by
  have hs : 𝟘<y*y := by
    rcases hy with a|a
    · have p := rev_lt a
      rw [neg_zero] at p
      have z:=TreeR.mul_pos p p
      rwa [neg_mul_neg] at z
    · exact TreeR.mul_pos a a
  have hh := above (x:=x*x) hs
  rw [h] at hh
  have hu := inside hh
  have hl := inside (x:= -x) (by rw [neg_mul_neg]; exact hh)
  have hl' := rev_lt hl
  rw [neg_neg] at hl'
  exact ⟨hl',hu⟩

private theorem rational_box (x y δ : F) (h : x*x+y*y=𝟙) (hy : RApart y 𝟘) (hδ : 𝟘<δ) :
    ∃ l h : Q, -(𝟙:Q)<l ∧ h<𝟙 ∧ l<h ∧ ∀ v : F, ofQ l<v → v<ofQ h → Tiny (v+ -x) δ := by
  obtain ⟨hl,hu⟩ := real_inside x y h hy
  obtain ⟨ε,hε,hεδ,hεu⟩ := smaller hδ (CNNA.PaperELag.gap_pos hu)
  obtain ⟨m,hm,hmε,hml⟩ := smaller hε (CNNA.PaperELag.gap_pos hl)
  have hmδ:=TreeR.lt_trans hmε hεδ
  have hmu:=TreeR.lt_trans hmε hεu
  have left : x+ -m<x := by
    have t:=rev_lt hm
    rw [neg_zero] at t
    have z:=TreeR.add_lt_add_right x t
    rwa [zero_add,add_comm (-m)] at z
  have right : x<x+m := above hm
  obtain ⟨l,hll,hlx⟩ := TreeR.exists_rat_between left
  obtain ⟨q,hxq,hqq⟩ := TreeR.exists_rat_between right
  have hll' : -(𝟙:F)<ofQ l := by
    have z:=TreeR.add_lt_add_right (-(𝟙:F)) hml
    rw [add_assoc,neg_neg,add_neg_cancel,add_zero] at z
    have zz:=TreeR.add_lt_add_right (-m) z
    rw [add_right_comm m,add_neg_cancel,zero_add] at zz
    exact TreeR.lt_trans zz hll
  have hqq' : ofQ q<𝟙 := by
    have z:=TreeR.add_lt_add_right x hmu
    rw [add_assoc,neg_add_cancel,add_zero,add_comm m x] at z
    exact TreeR.lt_trans hqq z
  have qlo : -(𝟙:Q)<l := by
    rcases TOField.lt_or_le (-(𝟙:Q)) l with z|z
    · exact z
    · have t:=ofQ_le_ofQ z
      rw [ofQ_neg,ofQ_one] at t
      exact False.elim (TreeR.not_lt_of_le t hll')
  have qhi : q<𝟙 := by
    rcases TOField.lt_or_le q (𝟙:Q) with z|z
    · exact z
    · have t:=ofQ_le_ofQ z
      rw [ofQ_one] at t
      exact False.elim (TreeR.not_lt_of_le t hqq')
  have qlt : l<q := by
    rcases TOField.lt_or_le l q with z|z
    · exact z
    · exact False.elim (TreeR.not_lt_of_le (ofQ_le_ofQ z) (TreeR.lt_trans hlx hxq))
  refine ⟨l,q,qlo,qhi,qlt,?_⟩
  intro v hv hv'
  have hlow := TreeR.lt_trans hll hv
  have hup := TreeR.lt_trans hv' hqq
  have lo': -δ≤v+ -x := by
    have t:=TreeR.add_lt_add_right (-x) hlow
    rw [add_right_comm,add_neg_cancel,zero_add] at t
    exact TreeR.le_of_lt (TreeR.lt_trans (rev_lt hmδ) t)
  have hi': v+ -x≤δ := by
    have t:=TreeR.add_lt_add_right (-x) hup
    rw [add_right_comm,add_neg_cancel,zero_add] at t
    exact TreeR.le_of_lt (TreeR.lt_trans t hmδ)
  exact ⟨lo',hi'⟩


theorem point_density (j : Child (r248Arity o)) (b : Bool) (X Y e : F)
    (hn : X*X+Y*Y=𝟙) (hY : RApart Y 𝟘) (he : 𝟘<e) :
    ¬¬∃ n : TreeN, Tiny (phaseX (ActualIntervals.block b n)+ -X) e ∧
      Tiny (phaseY (ActualIntervals.block b n)+ -Y) e := by
  obtain ⟨δ,hδ,hcos⟩ := cosine_box X Y e hn hY he
  obtain ⟨l,h,hl,hh,hlt,hrbox⟩ := rational_box X Y δ hn hY hδ
  have f : ∃ p : Bool, (if p then 𝟘<Y else Y<𝟘) := by
    rcases hY with a|a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  obtain ⟨p,hp⟩ := f
  obtain ⟨a,c,ha,hac,hc,hband⟩ := angular_band p l h hl hh hlt
  obtain ⟨f,m,hm,hmean,hbit,hf⟩ := translated_code (base b) a c ha hac hc
  intro hno
  have hnone : ∀ n, f n≤𝟘 := by
    intro n
    rcases hbit n with z|z
    · rw [z]; exact TreeR.le_refl _
    · exfalso
      apply hno
      refine ⟨n,?_⟩
      have t:=hf n z
      rw [phase_block] at t
      let k:=ActualIntervals.block b n
      obtain ⟨hside,hL,hH⟩ := hband k t.1 t.2
      have hbox := hrbox (phaseX k) (ofQ_lt_ofQ hL) (ofQ_lt_ofQ hH)
      have hside' : (𝟘<Y → 𝟘≤phaseY k) ∧ (Y<𝟘 → phaseY k≤𝟘) := by
        cases p
        · refine ⟨fun z => False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hp z)),?_⟩
          intro _
          have hy := ofQ_le_ofQ (TOField.le_of_not_lt hside)
          rw [ofQ_zero] at hy
          have hv := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt r162SqrtSevenReal_pos) hy
          rw [mul_zero,mul_comm] at hv
          exact hv
        · refine ⟨fun _ => ?_,fun z => False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans z hp))⟩
          have hy := ofQ_lt_ofQ hside
          rw [ofQ_zero] at hy
          exact TreeR.le_of_lt (TreeR.mul_pos hy r162SqrtSevenReal_pos)
      exact hcos _ _ (phase_unit_actual j k) hbox hside'
  exact TreeR.not_lt_of_le (mean_nonpositive hmean hnone) hm

end CNNA.PaperEWaiting.NativePointDensity
