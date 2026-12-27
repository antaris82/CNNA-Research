import Phase3_0271.D3LampCutoffLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperEWaiting.ActualCode
open CNNA.PaperEWaiting.LampCutoff CNNA.PaperEWaiting.LampCutoffLimit
open CNNA.PaperEWaiting CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperELag CNNA.PaperECompletion

namespace CNNA.PaperEWaiting.CutoffRate

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem small_scaled (C e : F) (hc : 𝟘<C) (he : 𝟘<e) : ∃ n : TreeN, C*ofQ (eps n)<e := by
  obtain ⟨v,hv⟩ := TreeR.exists_inv_of_apart (Or.inr hc : RApart C 𝟘)
  have hvp : 𝟘<v := c109_pos_of_mul_pos hc (by rw [mul_comm,hv]; exact TreeR.zero_lt_one)
  obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between (TreeR.mul_pos he hvp)
  have hq0 : 𝟘<q := by
    rcases TOField.lt_or_le 𝟘 q with z|z
    · exact z
    · have t:=ofQ_le_ofQ z
      rw [ofQ_zero] at t
      exact False.elim (TreeR.not_lt_of_le t hq)
  obtain ⟨n,hn⟩ := exists_eps_lt hq0
  have h := TreeR.mul_lt_mul_of_pos_left hc (TreeR.lt_trans (ofQ_lt_ofQ hn) hq')
  rw [mul_left_comm C e,hv,mul_one] at h
  exact ⟨n,h⟩

theorem le_of_scaled_eps {a b C : F} (hc : 𝟘<C) (h : ∀ n : TreeN, a≤b+C*ofQ (eps n)) : a≤b := by
  apply TreeR.le_of_not_lt
  intro ht
  obtain ⟨n,hn⟩ := small_scaled C (a+ -b) hc (CNNA.PaperELag.gap_pos ht)
  have hh:=TreeR.add_lt_add_right b hn
  rw [add_comm (C*ofQ (eps n)),add_assoc,neg_add_cancel,add_zero] at hh
  exact TreeR.not_lt_of_le (h n) hh

variable (p : N) (g : FFLateralSite)

theorem cutoff_sandwich (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) :
    let μ:=cutoff p g K G m hk hg
    𝟘<μ ∧ μ≤𝟙 ∧ 𝟙≤bound (eval K) m*(eval G*μ) ∧
    (eval K+ -𝟙)*(amplifier (factor (eval K)) m*μ)≤factor (eval K) := by
  let μ:=cutoff p g K G m hk hg
  let B:=bound (eval K) m
  let C:=B*eval G
  let J:=(eval K+ -𝟙)*amplifier (factor (eval K)) m
  have hB : 𝟘<B := by
    unfold B
    rw [bound_eq]
    exact TreeR.mul_pos twice_pos (amplifier_pos (factor_gt hk) m)
  have hC : 𝟘<C := TreeR.mul_pos hB (TreeR.lt_of_lt_of_le TreeR.zero_lt_one hg)
  have hJ : 𝟘<J := TreeR.mul_pos (CNNA.PaperELag.gap_pos hk) (amplifier_pos (factor_gt hk) m)
  have hlow : 𝟙≤C*μ := by
    apply le_of_scaled_eps hC
    intro n
    have h:=bracket_valid p g K G m hk hg n
    have hu : ofQ (hi K G m n)≤𝟙 := by rw [← ofQ_one]; exact ofQ_le_ofQ h.2.2.1
    have h0 : 𝟘≤ofQ (hi K G m n) := by
      rw [← ofQ_zero]
      exact ofQ_le_ofQ (TOField.le_trans h.1 h.2.1)
    have hh : 𝟙≤B*(eval G*ofQ (hi K G m n)) := by
      apply TreeR.le_of_not_lt
      intro ht
      exact h.2.2.2.2.1 ((lit_iff p g K G m (qconst (hi K G m n))).2 (by
        rw [eval_const]
        exact (window p g hk hg h0 hu m).1 ht))
    rw [← mul_assoc] at hh
    change 𝟙≤C*ofQ (hi K G m n) at hh
    have hd := (cutoff_near p g K G m hk hg n).2
    have h' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hC) hd
    rw [left_distrib] at h'
    exact TreeR.le_trans hh h'
  have hhi : J*μ≤factor (eval K) := by
    apply le_of_scaled_eps hJ
    intro n
    have h := bracket_valid p g K G m hk hg n
    have h0 : 𝟘≤ofQ (lo K G m n) := by rw [← ofQ_zero]; exact ofQ_le_ofQ h.1
    have hu : ofQ (lo K G m n)≤𝟙 := by rw [← ofQ_one]; exact ofQ_le_ofQ (TOField.le_trans h.2.1 h.2.2.1)
    have hl := (lit_iff p g K G m (qconst (lo K G m n))).1 h.2.2.2.1
    rw [eval_const] at hl
    have hh := (window p g hk hg h0 hu m).2 hl
    have h' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hJ) ((cutoff_near p g K G m hk hg n).1)
    rw [left_distrib] at h'
    have ht : J*ofQ (lo K G m n)<factor (eval K) := by unfold J; rwa [mul_assoc]
    exact TreeR.le_trans h' (TreeR.add_le_add_right _ (TreeR.le_of_lt ht))
  have hpos : 𝟘<μ := c109_pos_of_mul_pos hC (by rw [mul_comm]; exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one hlow)
  refine ⟨hpos,(cutoff_range p g K G m hk hg).2,?_,?_⟩
  · unfold C at hlow
    rwa [mul_assoc] at hlow
  · unfold J at hhi
    rwa [mul_assoc] at hhi

end CNNA.PaperEWaiting.CutoffRate
