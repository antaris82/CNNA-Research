import Phase3_0271.D3NativeTurnMetric

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAngle CNNA.PaperELag CNNA.PaperECarry CNNA.PaperELagCoding
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.PhaseParameter CNNA.PaperEWaiting.ActualIntervals
open CNNA.PaperEWaiting.NativeTurnMetric CNNA.PaperEWaiting.EarlyLocal CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperEWaiting.ChordWidth CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.PhaseLipschitz

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "q" => (ofQ quarterQ : F)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem quarter_angle : H*A (qconst (𝟘:Q))=q := by
  rw [at_zero _ (by rw [eval_const,ofQ_zero]),← halfR_agree,← ofQ_mul,CNNA.PaperEWaiting.Crossing.half_square]

private theorem unit_coords (j : Child (r248Arity o)) (k : TreeN) : Tiny (phaseX k) 𝟙 ∧ Tiny (phaseY k) 𝟙 := by
  have hn := phase_unit_actual j k
  obtain ⟨a,b,c,d⟩ := CNNA.PaperFNativeSampling.unit_coord_bounds (phaseX k,phaseY k) hn
  have b' := TreeR.neg_le_neg b
  have d' := TreeR.neg_le_neg d
  rw [neg_neg] at b' d'
  exact ⟨⟨b',a⟩,⟨d',c⟩⟩

private theorem tiny_of_nonneg {x e : F} (h : 𝟘≤x) (he : x≤e) : Tiny x e := by
  have h0 := TreeR.le_trans h he
  have h1 := flip h0
  rw [neg_zero] at h1
  exact ⟨TreeR.le_trans h1 h,he⟩

private theorem relative_turn (j : Child (r248Arity o)) (M ε : F) (hm : 𝟘<M) (_he : 𝟘≤ε) (heq : ε<q)
    (hM : ∀ k : TreeN, 𝟘≤C k →
      ((¬ 𝟘<Y k) → D k≤ -phaseY k ∧ -phaseY k≤M*D k) ∧
      ((𝟘<Y k) → 𝟙+ -D k≤phaseY k ∧ phaseY k≤M*(𝟙+ -D k)))
    (k : TreeN) (ht : D k≤ε ∨ 𝟙+ -D k≤ε) : Tiny (phaseX k+ -𝟙) (M*ε) ∧ Tiny (phaseY k) (M*ε) := by
  have hn := phase_unit_actual j k
  have ⟨hx,hy⟩ := unit_coords j k
  have hlo : ∃ a : F, 𝟘≤a ∧ a≤𝟙 ∧ a≤M*ε ∧ a*a=phaseY k*phaseY k ∧ Tiny (phaseY k) (M*ε) ∧ 𝟘≤phaseX k := by
    rcases ht with t|t
    · have h := TreeR.lt_of_le_of_lt t heq
      rw [← quarter_angle] at h
      obtain ⟨hn,hc⟩ := close_negative_turn k h
      have hx0 := ofQ_lt_ofQ hc
      rw [ofQ_zero] at hx0
      have e := (hM k (TOField.le_of_lt hc)).1 hn
      have b := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hm) t
      have hY0 : phaseY k≤𝟘 := by
        have u := ofQ_le_ofQ (TOField.le_of_not_lt hn)
        rw [ofQ_zero] at u
        have v := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt r162SqrtSevenReal_pos) u
        rw [mul_zero,mul_comm] at v
        exact v
      let a := -phaseY k
      have hbound := TreeR.le_trans e.2 b
      have ha : 𝟘≤a := nneg hY0
      have ha1 : a≤𝟙 := hy.negate.2
      have htiny := (tiny_of_nonneg ha hbound).negate
      change Tiny (-(-phaseY k)) (M*ε) at htiny
      rw [neg_neg] at htiny
      exact ⟨a,ha,ha1,hbound,neg_mul_neg _ _,htiny,TreeR.le_of_lt hx0⟩
    · have h := TreeR.lt_of_le_of_lt t heq
      rw [← quarter_angle] at h
      have z := TreeR.add_lt_add_right (D k) h
      rw [add_assoc,neg_add_cancel,add_zero] at z
      have w := TreeR.add_lt_add_right (-(H*A (qconst (𝟘:Q)))) z
      rw [add_right_comm,add_neg_cancel,zero_add] at w
      obtain ⟨hp,hc⟩ := close_positive_turn k w
      have hx0 := ofQ_lt_ofQ hc
      rw [ofQ_zero] at hx0
      have e := (hM k (TOField.le_of_lt hc)).2 hp
      have b := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hm) t
      have hbound := TreeR.le_trans e.2 b
      have hy0 := ofQ_lt_ofQ hp
      rw [ofQ_zero] at hy0
      have ha := TreeR.le_of_lt (TreeR.mul_pos hy0 r162SqrtSevenReal_pos)
      exact ⟨phaseY k,ha,hy.2,hbound,rfl,tiny_of_nonneg ha hbound,TreeR.le_of_lt hx0⟩
  obtain ⟨a,ha,ha1,hab,hsq,htiny,hx0⟩ := hlo
  have hn' : phaseX k*phaseX k+a*a=𝟙 := by rw [hsq,hn]
  have hg := gap_le_sine_square hx0 hx.2 hn'
  have ha2 := TreeR.mul_le_mul_of_nonneg_left ha ha1
  rw [mul_one] at ha2
  have hu := TreeR.le_trans hg (TreeR.le_trans ha2 hab)
  have h0 := gap_nonneg hx.2
  have h' := (tiny_of_nonneg h0 hu).negate
  rw [neg_add,neg_neg,add_comm] at h'
  exact ⟨h',htiny⟩

theorem phase_shift_bound (j : Child (r248Arity o)) : ∃ M : F, 𝟘<M ∧
    ∀ k t : TreeN, ∀ ε : F, 𝟘≤ε → ε<q → (D t≤ε ∨ 𝟙+ -D t≤ε) →
      Tiny (phaseX (k+t)+ -phaseX k) (M*ε) ∧ Tiny (phaseY (k+t)+ -phaseY k) (M*ε) := by
  obtain ⟨M,hM,hcomp⟩ := actual_turn_comparison j
  let B:=M+M
  have hB:=TreeR.lt_trans hM (above hM)
  refine ⟨B,hB,?_⟩
  intro k t ε he heq ht
  obtain ⟨hc,hs⟩ := relative_turn j M ε hM he heq hcomp t ht
  obtain ⟨hx,hy⟩ := unit_coords j k
  have hX := (hc.times hx).minus (hs.times hy)
  have hY := (hs.times hx).plus (hc.times hy)
  let X:=PE.var o
  let Y:=PE.var (s o)
  let C:=PE.var (s (s o))
  let T:=PE.var (s (s (s o)))
  let U:=PE.one
  have e : phaseX (k+t)+ -phaseX k = (phaseX t+ -𝟙)*phaseX k + -(phaseY t*phaseY k) := by
    rw [(rotation_shift k t).1]
    exact polyCheck_sound (lookup [phaseX k,phaseY k,phaseX t,phaseY t]) (show polyCheck
      (C*X+ -(T*Y)+ -X) ((C+ -U)*X+ -(T*Y))=true from by decide +kernel)
  have e' : phaseY (k+t)+ -phaseY k = phaseY t*phaseX k+(phaseX t+ -𝟙)*phaseY k := by
    rw [(rotation_shift k t).2]
    exact polyCheck_sound (lookup [phaseX k,phaseY k,phaseX t,phaseY t]) (show polyCheck
      (T*X+C*Y+ -Y) (T*X+(C+ -U)*Y)=true from by decide +kernel)
  rw [← e,← right_distrib] at hX
  rw [← e',← right_distrib] at hY
  exact ⟨hX,hY⟩

theorem phase_lipschitz (j : Child (r248Arity o)) : ∃ M : F, 𝟘<M ∧
    ∀ k l : TreeN, ∀ ε : F, 𝟘≤ε → ε<q → Tiny (D l+ -D k) ε →
      Tiny (phaseX l+ -phaseX k) (M*ε) ∧ Tiny (phaseY l+ -phaseY k) (M*ε) := by
  obtain ⟨M,hM,hs⟩ := phase_shift_bound j
  refine ⟨M,hM,?_⟩
  intro k l ε he heq ht
  have direct (a t : TreeN) (hh : Tiny (D (a+t)+ -D a) ε) :
      Tiny (phaseX (a+t)+ -phaseX a) (M*ε) ∧ Tiny (phaseY (a+t)+ -phaseY a) (M*ε) := by
    have h := d_add a t
    cases ecar : carry a t with
    | false =>
      rw [ecar,bit_zero,add_zero] at h
      have eq : D t=D (a+t)+ -D a := by
        have z:=congrArg (fun v : F => v+ -D a) h
        rwa [add_right_comm,add_neg_cancel,zero_add] at z
      exact hs a t ε he heq (Or.inl (eq.symm ▸ hh.2))
    | true =>
      rw [ecar,bit_one] at h
      have eq : 𝟙+ -D t= -(D (a+t)+ -D a) := by
        let A:=PE.var o
        let B:=PE.var (s o)
        let C:=PE.var (s (s o))
        let U:=PE.one
        have z := congrArg (fun v : F => v+ -D t+ -D (a+t)) h
        -- normalize both sides of the phase addition
        have e1 : D a+D t+ -D t+ -D (a+t)=D a+ -D (a+t) := by rw [add_assoc (D a),add_neg_cancel,add_zero]
        have e2 : D (a+t)+𝟙+ -D t+ -D (a+t)=𝟙+ -D t :=
          polyCheck_sound (lookup [D a,D t,D (a+t)]) (show polyCheck
            (C+U+ -B+ -C) (U+ -B)=true from by decide +kernel)
        rw [e1,e2] at z
        rw [neg_add,neg_neg,add_comm (-(D (a+t))) (D a)]
        exact z.symm
      exact hs a t ε he heq (Or.inr (eq.symm ▸ hh.negate.2))
  rcases TreeN.le_total k l with h|h
  · obtain ⟨t,e⟩ := TreeN.exists_of_le h
    rw [e] at ht ⊢
    exact direct k t ht
  · obtain ⟨t,e⟩ := TreeN.exists_of_le h
    rw [e] at ht ⊢
    have h' := ht.negate
    rw [neg_add,neg_neg,add_comm] at h'
    obtain ⟨a,b⟩ := direct l t h'
    have a':=a.negate
    have b':=b.negate
    rw [neg_add,neg_neg,add_comm] at a' b'
    exact ⟨a',b'⟩

end CNNA.PaperEWaiting.PhaseLipschitz
