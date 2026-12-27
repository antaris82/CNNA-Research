import Phase3_0271.D3EarlyBox
import Phase3_0271.D3PhaseParameter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEAngle CNNA.PaperELag
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.PhaseParameter
open CNNA.PaperEWaiting.AngleStrict CNNA.PaperEWaiting.EarlyInterior CNNA.PaperEWaiting.EarlyBox
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.EarlyProfile CNNA.PaperEWaiting.ActualCross
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.ActualCode CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.EarlySector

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

private theorem q_inside (q : Q) (h : -(𝟙:Q)<q ∧ q<𝟙) : Inside (qconst q) := by
  unfold Inside
  rw [eval_const,← ofQ_one,← ofQ_neg]
  exact ⟨ofQ_le_ofQ (TOField.le_of_lt h.1),ofQ_le_ofQ (TOField.le_of_lt h.2)⟩

private theorem angle_bounds (q : Q) (h : -(𝟙:Q)<q ∧ q<𝟙) : 𝟘 < H*A (qconst q) ∧ H*A (qconst q)<H := by
  have h1 := cosine.pos (qconst q) (by rw [eval_const,← ofQ_one]; exact ofQ_lt_ofQ h.2)
  have h2 := cosine.lt (qconst q) (by rw [eval_const,← ofQ_one,← ofQ_neg]; exact ofQ_lt_ofQ h.1)
  have z := TreeR.mul_lt_mul_of_pos_left c109_half_pos h2
  rw [mul_one] at z
  exact ⟨TreeR.mul_pos c109_half_pos h1,z⟩

private theorem half_lt_one : H < (𝟙:F) := by
  rw [← halfR_agree,← ofQ_one]
  exact ofQ_lt_ofQ ff_ew_half_facts.2.2

private theorem complement_half : (𝟙:F)+ -H=H := by
  calc
    (𝟙:F)+ -H=(H+H)+ -H := congrArg (fun a : F => a+ -H) c109_half_double.symm
    _=H := by rw [add_assoc,add_neg_cancel,add_zero]

private theorem cos_interval (l h : Q) (hl : -(𝟙:Q)<l) (hh : h<𝟙) (hlt : l<h) :
    𝟘 < H*A (qconst h) ∧ H*A (qconst h) < H*A (qconst l) ∧ H*A (qconst l)<H := by
  have hL : -(𝟙:Q)<l ∧ l<𝟙 := ⟨hl,TOField.lt_trans hlt hh⟩
  have hH : -(𝟙:Q)<h ∧ h<𝟙 := ⟨TOField.lt_trans hl hlt,hh⟩
  have p := strict_antitone (qconst l) (qconst h) (q_inside l hL) (q_inside h hH) (by rw [eval_const,eval_const]; exact ofQ_lt_ofQ hlt)
  exact ⟨(angle_bounds h hH).1,TreeR.mul_lt_mul_of_pos_left c109_half_pos p,(angle_bounds l hL).2⟩

private theorem negative_cos (k : TreeN) (l h : Q) (lo : H*A (qconst h)<D k) (hi : D k < H*A (qconst l))
    (hr : H*A (qconst l)<H) : ¬ 𝟘 < Y k ∧ l<C k ∧ C k<h := by
  have hn : ¬ 𝟘<Y k := fun p => TreeR.not_lt_of_le (positive_range k p) (TreeR.lt_trans hi hr)
  refine ⟨hn,?_,?_⟩
  · rcases TOField.lt_or_le l (C k) with z|z
    · exact z
    · have q := antitone (qconst (C k)) (qconst l) (by rw [eval_const,eval_const]; exact ofQ_le_ofQ z)
      have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) q
      rw [← negative_half k hn] at t
      exact False.elim (TreeR.not_lt_of_le t hi)
  · rcases TOField.lt_or_le (C k) h with z|z
    · exact z
    · have q := antitone (qconst h) (qconst (C k)) (by rw [eval_const,eval_const]; exact ofQ_le_ofQ z)
      have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) q
      rw [← negative_half k hn] at t
      exact False.elim (TreeR.not_lt_of_le t lo)

private theorem positive_cos (k : TreeN) (l h : Q) (lo : 𝟙+ -(H*A (qconst l))<D k) (hi : D k < 𝟙+ -(H*A (qconst h)))
    (hr : H*A (qconst l)<H) : 𝟘 < Y k ∧ l<C k ∧ C k<h := by
  have ht := TreeR.add_lt_add_right 𝟙 (rev_lt hr)
  rw [add_comm (-H),complement_half,add_comm (-(H*A (qconst l)))] at ht
  have hY : 𝟘<Y k := by
    rcases TOField.lt_or_le 𝟘 (Y k) with z|z
    · exact z
    · have h := negative_range k (fun p => TOField.not_lt_of_le z p)
      exact False.elim (TreeR.not_lt_of_le h (TreeR.lt_trans ht lo))
  refine ⟨hY,?_,?_⟩
  · rcases TOField.lt_or_le l (C k) with z|z
    · exact z
    · have q := antitone (qconst (C k)) (qconst l) (by rw [eval_const,eval_const]; exact ofQ_le_ofQ z)
      have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) q
      have u := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg t)
      rw [← positive_half k hY] at u
      exact False.elim (TreeR.not_lt_of_le u lo)
  · rcases TOField.lt_or_le (C k) h with z|z
    · exact z
    · have q := antitone (qconst h) (qconst (C k)) (by rw [eval_const,eval_const]; exact ofQ_le_ofQ z)
      have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) q
      have u := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg t)
      rw [← positive_half k hY] at u
      exact False.elim (TreeR.not_lt_of_le u hi)

theorem angular_band (p : Bool) (l h : Q) (hl : -(𝟙:Q)<l) (hh : h<𝟙) (hlt : l<h) :
    ∃ a b : F, 𝟘<a ∧ a<b ∧ b<𝟙 ∧ ∀ k : TreeN, a<D k → D k<b →
      (if p then 𝟘<Y k else ¬ 𝟘<Y k) ∧ l<C k ∧ C k<h := by
  obtain ⟨hp,hb,hu⟩ := cos_interval l h hl hh hlt
  cases p
  · exact ⟨H*A (qconst h),H*A (qconst l),hp,hb,TreeR.lt_trans hu half_lt_one,
      fun k hk hk' => negative_cos k l h hk hk' hu⟩
  · let a:=𝟙+ -(H*A (qconst l))
    let b:=𝟙+ -(H*A (qconst h))
    have hA := CNNA.PaperELag.gap_pos (TreeR.lt_trans hu half_lt_one)
    have hAB := TreeR.add_lt_add_right 𝟙 (rev_lt hb)
    rw [add_comm (-(H*A (qconst l))),add_comm (-(H*A (qconst h)))] at hAB
    have hB := TreeR.add_lt_add_right (-(H*A (qconst h))) hp
    rw [zero_add,add_neg_cancel] at hB
    have hB' := TreeR.add_lt_add_right 𝟙 hB
    rw [add_comm (-(H*A (qconst h))),zero_add] at hB'
    exact ⟨a,b,hA,hAB,hB',fun k hk hk' => positive_cos k l h hk hk' hu⟩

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

theorem actual_early_sector (j : Child (r248Arity o)) (i : Bool) (ε : F) (hε : 𝟘<ε) :
    ∃ a b : F, 𝟘<a ∧ a<b ∧ b<𝟙 ∧ ∀ n : TreeN,
      a<D (earlyBlock i n) → D (earlyBlock i n)<b →
      starts i true (earlyBlock i n)=true ∧ 𝟘<excess i true (earlyBlock i n) ∧ excess i true (earlyBlock i n)<ε := by
  obtain ⟨X,Y,hn,hY,had⟩ := early_interior i ε hε
  obtain ⟨e,he,hadb⟩ := admissible_box i ε X Y had
  obtain ⟨δ,hδ,hcos⟩ := cosine_box X Y e hn hY he
  obtain ⟨l,h,hl,hh,hlt,hrbox⟩ := rational_box X Y δ hn hY hδ
  have f : ∃ p : Bool, (if p then 𝟘<Y else Y<𝟘) := by
    rcases hY with a|a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  obtain ⟨p,hp⟩ := f
  obtain ⟨a,b,ha,hab,hb,hband⟩ := angular_band p l h hl hh hlt
  refine ⟨a,b,ha,hab,hb,?_⟩
  intro n hlow hhigh
  let k := earlyBlock i n
  obtain ⟨hside,hL,hH⟩ := hband k hlow hhigh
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
  obtain ⟨hX,hY'⟩ := hcos _ _ (phase_unit_actual j k) hbox hside'
  obtain ⟨h1,h2,h3,h4,h5⟩ := hadb _ _ hX hY'
  obtain ⟨hs,heq⟩ := early_profile_start j i n ⟨TreeR.le_of_lt h1,h2⟩ ⟨h3,h4⟩
  have hpositive := gap_pos h3
  rw [heq]
  exact ⟨hs,hpositive,h5⟩

end CNNA.PaperEWaiting.EarlySector
