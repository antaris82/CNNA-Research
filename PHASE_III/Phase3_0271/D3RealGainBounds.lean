import Phase3_0271.D3ActualWaitRate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEAlgorithm CNNA.PaperEWaiting.ContactCross
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.LevelBands
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualWaitingMean CNNA.PaperEWaiting.ActualProfileBands
open CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.ActualCross
open CNNA.PaperEWaiting.TransverseArcBound CNNA.PaperEWaiting.LevelCover CNNA.PaperEWaiting.CircularCover
open CNNA.PaperEWaiting.CoverMeanBound CNNA.PaperEWaiting.FiniteUnionBounds CNNA.PaperEWaiting.BandAlgebra
open CNNA.PaperEWaiting.LampCutoffLimit CNNA.PaperEWaiting.CutoffRate CNNA.PaperEPrototype.ReturnStep


open CNNA.PaperEWaiting.ActualWaitUpper CNNA.PaperEWaiting.ActualWaitLower
open CNNA.PaperEWaiting.LowerCrossMargin CNNA.PaperEWaiting.ClosedIntervalMean
open CNNA.PaperEWaiting.PhaseArc CNNA.PaperECompletion CNNA.PaperEWindow CNNA.PaperERegeneration
open CNNA.PaperEWaiting.TransverseStability CNNA.PaperEWaiting.ThresholdPartition
open CNNA.PaperELimit
namespace CNNA.PaperEWaiting.RealGainBounds
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "N" => OmegaNode o
local notation "num" => (TreeR.natR : TreeN→F)
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
theorem upper_band_mean (j : Child (r248Arity o)) (i b e : Bool) :
    ∃ ε C : F, 𝟘<ε ∧ 𝟘≤C ∧ ∀ μ : F, 𝟘≤μ→μ≤ε→∀ (f : TreeN→F) (x : F),
    Mean f x → (∀ n, f n=𝟘∨f n=𝟙) →
    (∀ n, f n=𝟙→outer i b e n 𝟘 μ∨outer i b e n 𝟙 μ) → x≤C*μ := by
  let a:=cA i
  let z:=cB i (share e)
  have hP:=coefficient_norm_positive i (share e)
  obtain ⟨ε0,C0,hε0,hC0,h0⟩:=single_level_cover j a z (eval (threshold i b e false)) b hP (threshold_apart_radius i b e false)
  obtain ⟨ε1,C1,hε1,hC1,h1⟩:=single_level_cover j a z (eval (threshold i b e true)) b hP (threshold_apart_radius i b e true)
  obtain ⟨ε,hε,hε0',hε1'⟩:=smaller hε0 hε1
  have hCC:=TreeR.add_le_add hC0 hC1
  rw [zero_add] at hCC
  refine ⟨ε,C0+C1,hε,hCC,?_⟩
  intro μ hμ0 hμ f x hm hbit houter
  have hL:=h0 μ hμ0 (TreeR.le_trans hμ (TreeR.le_of_lt hε0'))
  have hU:=h1 μ hμ0 (TreeR.le_trans hμ (TreeR.le_of_lt hε1'))
  apply TreeR.le_of_not_lt
  intro ht
  apply hL
  rintro ⟨l,hl,hcl⟩
  apply hU
  rintro ⟨r,hr,hcr⟩
  have hc : ∀ n, f n=𝟙 → ¬¬anyClosure (l++r) (phaseAt (base b) n) := by
    intro n h
    rcases houter n h with h|h
    · have h' : outer i b e n (ofQ (levelQ false)) μ := by
        change outer i b e n (ofQ (𝟘:Q)) μ
        rwa [ofQ_zero]
      exact nn_map (hcl n (level_proximity i b e false μ n h')) (fun z=>(append_closure _ _ _).2 (Or.inl z))
    · have h' : outer i b e n (ofQ (levelQ true)) μ := by
        change outer i b e n (ofQ (𝟙:Q)) μ
        rwa [ofQ_one]
      exact nn_map (hcr n (level_proximity i b e true μ n h')) (fun z=>(append_closure _ _ _).2 (Or.inr z))
  have bound:=cover_bound (base b) (l++r) hm hbit hc
  have hsum:=TreeR.add_le_add hl hr
  rw [← right_distrib] at hsum
  rw [lengthSum_append] at bound
  exact TreeR.not_lt_of_le (TreeR.le_trans bound hsum) ht

theorem lower_band_mean (j : Child (r248Arity o)) (i e : Bool) :
    ∃ ε C : F, 𝟘<ε ∧ 𝟘<C ∧ ∀ μ : F, 𝟘<μ→μ≤ε→μ≤𝟙→∀ (f : TreeN→F) (x : F),
    Mean f x → (∀ n, f n=𝟘∨f n=𝟙) →
    (∀ n, inner i (contactParity i e) e n (contactLevel i e) μ→f n=𝟙) →
    C*μ≤x := by
  obtain ⟨ε,c,hε,hc,hI⟩:=lower_interval j i e
  refine ⟨ε,H*c,hε,TreeR.mul_pos c109_half_pos hc,?_⟩
  intro μ hμ0 hμ hμ1 f x hm hbit hinner
  let b:=contactParity i e
  apply TreeR.le_of_not_lt
  intro ht
  apply hI μ hμ0 hμ hμ1
  rintro ⟨I,hL,hW⟩
  let d:=H*(c*μ)
  have hd:=TreeR.mul_pos c109_half_pos (TreeR.mul_pos hc hμ0)
  obtain ⟨A,hA,_⟩:=bracket I (base b) d hd
  have hz : ∀ n, A.lo n≤f n := by
    intro n
    rcases (A.loCode n).1 with z|z
    · rw [z]
      rcases hbit n with h|h
      · rw [h]; exact TreeR.le_refl _
      · rw [h]; exact TreeR.le_of_lt TreeR.zero_lt_one
    · have t:=A.loStrong n z
      have w:=hW n ⟨TreeR.le_of_lt t.1,TreeR.le_of_lt t.2⟩
      rw [z,hinner n w]
      exact TreeR.le_refl _
  have hsum:=TreeR.le_trans hA (TreeR.add_le_add_right d (mean_order A.loMean hm hz))
  rw [hL] at hsum
  have hsum' : d+d≤x+d := by rw [show d+d=c*μ from half_split _]; exact hsum
  have h:d≤x:=by
    have t:=TreeR.add_le_add_right (-d) hsum'
    rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at t
  change H*(c*μ)≤x at h
  rw [← mul_assoc] at h
  exact TreeR.not_lt_of_le h ht



variable (p : N) (g : FFLateralSite)

theorem real_wait_band (j : Child (r248Arity o)) (κ G : F) (hk : 𝟙<κ) (hg : 𝟙≤G)
    (m : TreeN) (i b e : Bool) (n : TreeN) (u v : F)
    (hu : bound κ m*(G*u)=𝟙) (hv : (κ+ -𝟙)*(amplifier (factor κ) m*v)=factor κ) :
    let k:=ActualIntervals.block b n
    ((inner i b e n 𝟘 u∨inner i b e n 𝟙 u)→ waiting p g κ G (excess i e) m k) ∧
    (waiting p g κ G (excess i e) m k→outer i b e n 𝟘 v∨outer i b e n 𝟙 v) := by
  let k:=ActualIntervals.block b n
  have hG:=TreeR.lt_of_lt_of_le TreeR.zero_lt_one hg
  have hP:=amplifier_pos (factor_gt hk) m
  have hB:𝟘<bound κ m:=by rw [bound_eq]; exact TreeR.mul_pos twice_pos hP
  have hd:=gap_pos hk
  have hW1 : 𝟘<excess i e k ∧ excess i e k<u→waiting p g κ G (excess i e) m k := by
    intro h
    have t:=TreeR.mul_lt_mul_of_pos_left hB (TreeR.mul_lt_mul_of_pos_left hG h.2)
    rw [hu] at t
    exact ⟨h.1,(window p g hk hg (TreeR.le_of_lt h.1) (excess_bounds j i e k).2 m).1 t⟩
  have hW2 : waiting p g κ G (excess i e) m k→𝟘<excess i e k ∧ excess i e k≤v := by
    intro h
    have t:=(window p g hk hg (TreeR.le_of_lt h.1) (excess_bounds j i e k).2 m).2 h.2
    refine ⟨h.1,TreeR.le_of_not_lt ?_⟩
    intro z
    have w:=TreeR.mul_lt_mul_of_pos_left hd (TreeR.mul_lt_mul_of_pos_left hP z)
    rw [hv] at w
    exact TreeR.lt_irrefl _ (TreeR.lt_trans w t)
  have lower : ∀ l : F, ∀ r : TreeN, num r=num n+l → inner i b e n l u →
      waiting p g κ G (excess i e) m k := by
    intro l r hr h
    have z:=level_excess j i b e n r l hr ⟨h.1,h.2.1⟩
    exact hW1 ⟨z.1,by rw [z.2]; exact h.2.2⟩
  constructor
  · intro h
    rcases h with ht|ht
    · exact lower 𝟘 n (add_zero _).symm ht
    · exact lower 𝟙 (s n) (next_num n) ht
  · intro h
    have z:=hW2 h
    have hs: starts i e k=true := (excess_pos_iff j i e k).1 z.1
    have upper : ∀ l : F, ∀ r : TreeN, num r=num n+l →
        before i e k<num r → num r<eval (input i e k) → outer i b e n l v := by
      intro l r hr ha hb
      have t:=(mark_level j i b e n r l hr).2 ⟨ha,hb⟩
      have w:=level_excess j i b e n r l hr t
      exact ⟨t.1,t.2,by rw [← w.2]; exact z.2⟩
    rcases (two_levels j i b e n).1 hs with a|a
    · exact Or.inl (upper 𝟘 n (add_zero _).symm a.1 a.2.1)
    · exact Or.inr (upper 𝟙 (s n) (next_num n) a.1 a.2.1)

theorem eventually_scale (κ : F) (hk : 𝟙<κ) (C ε : F) (hε : 𝟘<ε) :
    ∃ M : TreeN, ∀ m : TreeN, M.PathLE m → C≤ε*amplifier (factor κ) m := by
  let Rf:=factor κ
  have hR:=factor_gt hk
  have hd:=gap_pos hR
  obtain ⟨M,hM⟩:=absorb (TreeR.mul_pos hε hd) C
  refine ⟨M,?_⟩
  intro m hm
  have t:=hM m hm
  change C≤num m*(ε*(Rf+ -𝟙)) at t
  rw [← mul_assoc,mul_comm (num m) ε,mul_assoc] at t
  have h:=bernoulli hR m
  have z:=TreeR.add_le_add_right (num m*(Rf+ -𝟙)) (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
  rw [zero_add] at z
  exact TreeR.le_trans t (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hε) (TreeR.le_trans z h))

theorem conditional_real_mean_rate (j : Child (r248Arity o)) (i e : Bool) (κ G : F)
    (hk : 𝟙<κ) (hg : 𝟙≤G) :
    ∃ A B : F, 𝟘<A ∧ 𝟘<B ∧ ∃ M : TreeN, ∀ m : TreeN, M.PathLE m →
      ∀ (f : TreeN→F) (x : F), Codes f (fun n=>waiting p g κ G (excess i e) m
      (ActualIntervals.block (contactParity i e) n)) → Mean f x →
      A≤amplifier (factor κ) m*x ∧ amplifier (factor κ) m*x≤B := by
  let b:=contactParity i e
  let d:=κ+ -𝟙
  let Rf:=factor κ
  let T:=(𝟙+𝟙:F)*G
  have hd:=gap_pos hk
  have hR:=factor_gt hk
  have hR0:=TreeR.lt_trans TreeR.zero_lt_one hR
  have hT:=TreeR.mul_pos twice_pos (TreeR.lt_of_lt_of_le TreeR.zero_lt_one hg)
  obtain ⟨u,hu,huT⟩:=positive_inverse T hT
  obtain ⟨v,hv,hvd⟩:=positive_inverse d hd
  let U:=Rf*v
  have hU:=TreeR.mul_pos hR0 hv
  obtain ⟨εL,c,hεL,hc,hL⟩:=lower_band_mean j i e
  obtain ⟨εU,C,hεU,hC,hUpp⟩:=upper_band_mean j i b e
  obtain ⟨ε,hε,heL,heU⟩:=smaller hεL hεU
  obtain ⟨δ,hδ,hδε,hδ1⟩:=smaller hε (TreeR.zero_lt_one (K:=QStar))
  obtain ⟨M,hM⟩:=eventually_scale κ hk (u+U) δ hδ
  let A:=c*u
  let B:=(C+𝟙)*U
  have hC':𝟘<C+𝟙:=TreeR.lt_of_le_of_lt hC (above (x:=C) TreeR.zero_lt_one)
  refine ⟨A,B,TreeR.mul_pos hc hu,TreeR.mul_pos hC' hU,M,?_⟩
  intro m hm f x hf hm'
  let P:=amplifier Rf m
  have hP:=amplifier_pos hR m
  obtain ⟨w,hw,hwP⟩:=positive_inverse P hP
  let lo:=u*w
  let hi:=U*w
  have hlo:=TreeR.mul_pos hu hw
  have hhi:=TreeR.mul_pos hU hw
  have hM':u+U≤δ*P:=hM m hm
  have t:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hw) hM'
  rw [mul_left_comm w δ,mul_comm w P,hwP,mul_one,left_distrib,mul_comm w u,mul_comm w U] at t
  have hld:lo≤δ:=TreeR.le_trans (TreeR.le_of_lt (above (x:=lo) hhi)) t
  have hud:hi≤δ:=TreeR.le_trans (TreeR.le_of_lt (show hi<lo+hi from by rw [add_comm]; exact above hlo)) t
  have el : bound κ m*(G*lo)=𝟙 := by
    rw [bound_eq]
    change ((𝟙+𝟙:F)*P)*(G*(u*w))=𝟙
    rw [mul_assoc,mul_left_comm P G,← mul_assoc (𝟙+𝟙:F) G,← mul_assoc T P,mul_assoc T P (u*w)]
    rw [mul_left_comm P u,hwP,mul_one,huT]
  have eh : d*(P*hi)=Rf := by
    change d*(P*((Rf*v)*w))=Rf
    rw [mul_left_comm P (Rf*v),hwP,mul_one,mul_left_comm d Rf,hvd,mul_one]
  have hband:=fun n=>real_wait_band p g j κ G hk hg m i b e n lo hi el eh
  have ht : contactLevel i e=𝟘∨contactLevel i e=𝟙 := by
    cases i <;> cases e <;> first | exact Or.inl ofQ_zero | exact Or.inr ofQ_one
  have hbit : ∀ n, f n=𝟘∨f n=𝟙 := fun n=>(hf n).elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
  have hlow : ∀ n, inner i b e n (contactLevel i e) lo→f n=𝟙 := by
    intro n z
    have t:(inner i b e n 𝟘 lo∨inner i b e n 𝟙 lo):=ht.elim (fun h=>Or.inl (h ▸ z)) (fun h=>Or.inr (h ▸ z))
    have q:=(hband n).1 t
    rcases hf n with h|h
    · exact False.elim (h.2 q)
    · exact h.1
  have hhigh : ∀ n, f n=𝟙→outer i b e n 𝟘 hi∨outer i b e n 𝟙 hi := by
    intro n z
    apply (hband n).2
    rcases hf n with h|h
    · exact False.elim (TreeR.lt_irrefl _ ((h.1.symm.trans z) ▸ TreeR.zero_lt_one))
    · exact h.2
  have L:=hL lo hlo (TreeR.le_trans hld (TreeR.le_of_lt (TreeR.lt_trans hδε heL)))
    (TreeR.le_trans hld (TreeR.le_of_lt hδ1)) f x hm' hbit hlow
  have U':=hUpp hi (TreeR.le_of_lt hhi) (TreeR.le_trans hud (TreeR.le_of_lt (TreeR.lt_trans hδε heU))) f x hm' hbit hhigh
  have l:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hP) L
  change P*(c*(u*w))≤P*x at l
  rw [mul_left_comm P c,mul_left_comm P u,hwP,mul_one] at l
  have r:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hP) U'
  change P*x≤P*(C*(U*w)) at r
  rw [mul_left_comm P C,mul_left_comm P U,hwP,mul_one] at r
  have v':=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hU) (TreeR.le_of_lt (above (x:=C) TreeR.zero_lt_one))
  rw [mul_comm U C,mul_comm U (C+𝟙)] at v'
  exact ⟨l,TreeR.le_trans r v'⟩

end CNNA.PaperEWaiting.RealGainBounds
