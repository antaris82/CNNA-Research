import Phase3_0271.D3LowerInterval

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualCross CNNA.PaperEWaiting.ActualIntervals
open CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.EarlyBox CNNA.PaperEWaiting.NativePointDensity
open CNNA.PaperEWaiting.LowerCrossMargin CNNA.PaperEWaiting.ProfilePhaseLipschitz CNNA.PaperEWaiting.LowerInterval
open CNNA.PaperEWaiting.ClosedIntervalMean CNNA.PaperEWaiting.ActualWaitingMean CNNA.PaperEWaiting.LevelBands
open CNNA.PaperEWaiting.TransverseStability CNNA.PaperEWaiting.LampCutoffLimit CNNA.PaperEWaiting.CutoffRate
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperEWaiting.PhaseParameter CNNA.PaperEAngle
open CNNA.PaperEWaiting.ContactCross CNNA.PaperERegeneration

open CNNA.PaperEWaiting.PhaseArc
namespace CNNA.PaperEWaiting.ActualWaitLower
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "H" => c109Half
local notation "N" => OmegaNode o
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

private theorem remove_le {x y z : F} (h : x+z≤y+z) : x≤y := by
  have t:=TreeR.add_le_add_right (-z) h
  rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at t

private theorem preserve_lower {r x y e : F} (h : Tiny (y+ -x) e) (hm : e < x+ -r) : r < y := by
  have h1 := TreeR.add_lt_add_right r hm
  rw [add_assoc,neg_add_cancel,add_zero,add_comm e r] at h1
  exact rem_lt (TreeR.lt_of_lt_of_le h1 (from_small h).2)

private theorem preserve_upper {r x y e : F} (h : Tiny (y+ -x) e) (hm : e < r+ -x) : y < r := by
  have h1 := TreeR.add_lt_add_right x hm
  rw [add_assoc,neg_add_cancel,add_zero,add_comm e x] at h1
  exact TreeR.lt_of_le_of_lt (from_small h).1 h1

private theorem half_lt_one : H<(𝟙:F) := by
  rw [← halfR_agree,← ofQ_one]
  exact ofQ_lt_ofQ ff_ew_half_facts.2.2

theorem lower_interval (j : Child (r248Arity o)) (i e : Bool) :
    ∃ ε c : F, 𝟘<ε ∧ 𝟘<c ∧ ∀ μ : F, 𝟘<μ→μ≤ε→μ≤𝟙→
    ¬¬∃ I : Interval, I.length=c*μ ∧ ∀ n : TreeN,
      I.closure (phaseAt (base (contactParity i e)) n) →
      inner i (contactParity i e) e n (contactLevel i e) μ := by
  obtain ⟨ε,margin,C,hε,hm,hC,hpoint⟩:=uniform_margin_point i e
  obtain ⟨T,hT,hlip⟩:=joint_profile_lip j i e
  obtain ⟨a0,ha0,ham,hac⟩:=smaller hm hC
  obtain ⟨a,ha,ha0',haH⟩:=smaller ha0 c109_half_pos
  obtain ⟨v,hv,hTv⟩:=positive_inverse T hT
  obtain ⟨c,hc,hcv,hcq⟩:=smaller (TreeR.mul_pos (TreeR.mul_pos c109_half_pos ha) hv) quarter_pos
  refine ⟨ε,c,hε,hc,?_⟩
  intro μ hμ hμε hμ1
  let b:=contactParity i e
  let l:=contactLevel i e
  let z:=H*(a*μ)
  have hz:=TreeR.mul_pos c109_half_pos (TreeR.mul_pos ha hμ)
  let r:=c*μ
  have hr:=TreeR.mul_pos hc hμ
  have hrq : r<ofQ quarterQ := by
    have k:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hc) hμ1
    rw [mul_one] at k
    exact TreeR.lt_of_le_of_lt k hcq
  have hTr : T*r≤z := by
    have k:=TreeR.mul_lt_mul_of_pos_left hT hcv
    rw [mul_left_comm T (H*a),hTv,mul_one] at k
    have t:=TreeR.mul_lt_mul_of_pos_left hμ k
    rw [mul_comm μ (T*c),mul_comm μ (H*a),mul_assoc,mul_assoc] at t
    exact TreeR.le_of_lt t
  obtain ⟨X,Y,hXY,hY,hpre,hpost0,hpost1⟩:=hpoint μ hμ hμε
  obtain ⟨δ1,hδ1,hB1⟩:=profile_box i (ActualCross.parity b) (preFrac e) z hz
  obtain ⟨δ2,hδ2,hB2⟩:=profile_box i (ActualCross.parity b) (share e) z hz
  obtain ⟨δ,hδ,hδa,hδb⟩:=smaller hδ1 hδ2
  intro hno
  apply point_density j b X Y δ hXY hY hδ
  rintro ⟨n,hX,hY'⟩
  let k:=ActualIntervals.block b n
  have hp:=hB1 (phaseX k) (phaseY k) X Y (hX.widen (TreeR.le_of_lt hδa)) (hY'.widen (TreeR.le_of_lt hδa))
  have hq:=hB2 (phaseX k) (phaseY k) X Y (hX.widen (TreeR.le_of_lt hδb)) (hY'.widen (TreeR.le_of_lt hδb))
  change Tiny (preValue i e (phaseX k) (phaseY k)+ -(preValue i e X Y)) z at hp
  change Tiny (postValue i e (phaseX k) (phaseY k)+ -(postValue i e X Y)) z at hq
  obtain ⟨I,hI,hnear⟩:=centered_interval (D k) r (d_range k) hr hrq
  apply hno
  refine ⟨I,hI,?_⟩
  intro n' hn'
  let k':=ActualIntervals.block b n'
  have hv:=hnear (D k') (by rw [← phase_block]; exact hn')
  obtain ⟨hp',hq'⟩:=hlip k k' r (TreeR.le_of_lt hr) hrq hv
  have u:=(hp'.widen hTr).plus hp
  have w:=(hq'.widen hTr).plus hq
  rw [show z+z=a*μ from half_split _,add_assoc,← add_assoc (-(preValue i e (phaseX k) (phaseY k))),neg_add_cancel,zero_add] at u
  rw [show z+z=a*μ from half_split _,add_assoc,← add_assoc (-(postValue i e (phaseX k) (phaseY k))),neg_add_cancel,zero_add] at w
  have haμm:a*μ<margin := by
    have t:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ha) hμ1
    rw [mul_one] at t
    exact TreeR.lt_of_le_of_lt t (TreeR.lt_trans ha0' ham)
  have haμC:=TreeR.mul_lt_mul_of_pos_left hμ (TreeR.lt_trans ha0' hac)
  rw [mul_comm μ a,mul_comm μ C] at haμC
  have haμH:=TreeR.mul_lt_mul_of_pos_left hμ haH
  rw [mul_comm μ a,mul_comm μ H] at haμH
  have hpm:=TreeR.add_lt_add_right (-(preValue i e X Y)) hpre
  rw [add_right_comm,add_neg_cancel,zero_add] at hpm
  have hgap:=TreeR.lt_trans haμm hpm
  have h1:=preserve_upper u hgap
  have h2:=preserve_lower w (TreeR.lt_of_lt_of_le haμC hpost0)
  have h3' : postValue i e X Y+a*μ<l+μ := by
    have t:=TreeR.add_le_add_right l hpost1
    rw [add_assoc,neg_add_cancel,add_zero,add_comm (H*μ) l] at t
    have t':=TreeR.add_le_add_right (a*μ) t
    have z':=TreeR.add_lt_add_right (H*μ) haμH
    rw [add_comm (a*μ) (H*μ)] at z'
    rw [half_split] at z'
    exact TreeR.lt_of_le_of_lt t' (by rw [add_assoc]; have v:=TreeR.add_lt_add_right l z'; rwa [add_comm (H*μ+a*μ) l,add_comm μ l] at v)
  have h3:=TreeR.lt_of_le_of_lt (from_small w).1 h3'
  have h4:=TreeR.add_lt_add_right (-l) h3
  rw [add_right_comm l,add_neg_cancel,zero_add] at h4
  exact ⟨h1,h2,h4⟩


variable (p : N) (g : FFLateralSite)

theorem wait_lower_small (j : Child (r248Arity o)) (i e : Bool) :
    ∃ ε C : F, 𝟘<ε ∧ 𝟘<C ∧ ∀ (K G : Quad) (m : TreeN)
      (hk : 𝟙<eval K) (hg : 𝟙≤eval G),
      let μ:=cutoff p g K G m hk hg
      μ≤ε → ∀ x : F, Mean (fun n=>waitCode K G i e m (ActualIntervals.block (contactParity i e) n)) x → C*μ≤x := by
  obtain ⟨ε,c,hε,hc,hI⟩:=lower_interval j i e
  refine ⟨ε,H*c,hε,TreeR.mul_pos c109_half_pos hc,?_⟩
  intro K G m hk hg
  let μ:=cutoff p g K G m hk hg
  let b:=contactParity i e
  change μ≤ε→∀ x : F, Mean (fun n=>waitCode K G i e m (ActualIntervals.block b n)) x → (H*c)*μ≤x
  intro hμ x hm
  have hμ0:𝟘<μ:=(cutoff_sandwich p g K G m hk hg).1
  have hμ1:μ≤𝟙:=(cutoff_sandwich p g K G m hk hg).2.1
  apply TreeR.le_of_not_lt
  intro ht
  apply hI μ hμ0 hμ hμ1
  rintro ⟨I,hL,hW⟩
  let d:=H*(c*μ)
  have hd:=TreeR.mul_pos c109_half_pos (TreeR.mul_pos hc hμ0)
  obtain ⟨A,hA,_⟩:=bracket I (base b) d hd
  have hz : ∀ n, A.lo n≤waitCode K G i e m (ActualIntervals.block b n) := by
    intro n
    rcases (A.loCode n).1 with z|z
    · rw [z]
      exact (codes_bdd (wait_codes p g K G i e m) (ActualIntervals.block b n)).1
    · have t:=A.loStrong n z
      have w:=hW n ⟨TreeR.le_of_lt t.1,TreeR.le_of_lt t.2⟩
      have hlevel : contactLevel i e=𝟘∨contactLevel i e=𝟙 := by
        cases i <;> cases e <;> first
        | exact Or.inl ofQ_zero
        | exact Or.inr ofQ_one
      have hw : waiting p g (eval K) (eval G) (excess i e) m (ActualIntervals.block b n) := by
        apply (window_bands p g j K G m hk hg i b e n).1
        rcases hlevel with h|h
        · exact Or.inl (h ▸ w)
        · exact Or.inr (h ▸ w)
      rcases wait_codes p g K G i e m (ActualIntervals.block b n) with h|h
      · exact False.elim (h.2 hw)
      · rw [z,h.1]
        exact TreeR.le_refl _
  have hsum:=TreeR.le_trans hA (TreeR.add_le_add_right d (mean_order A.loMean hm hz))
  rw [hL] at hsum
  have hsum' : d+d≤x+d := by rw [show d+d=c*μ from half_split _]; exact hsum
  have h:=remove_le hsum'
  change H*(c*μ)≤x at h
  rw [← mul_assoc] at h
  exact TreeR.not_lt_of_le h ht

end CNNA.PaperEWaiting.ActualWaitLower
