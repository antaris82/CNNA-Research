import Phase3_0271.D3LevelCover
import Phase3_0271.D3CutoffRate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEAlgorithm CNNA.PaperEWaiting.ContactCross
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.LevelBands
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualWaitingMean CNNA.PaperEWaiting.ActualProfileBands
open CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.ActualCross
open CNNA.PaperEWaiting.TransverseArcBound CNNA.PaperEWaiting.LevelCover CNNA.PaperEWaiting.CircularCover
open CNNA.PaperEWaiting.CoverMeanBound CNNA.PaperEWaiting.FiniteUnionBounds CNNA.PaperEWaiting.BandAlgebra
open CNNA.PaperEWaiting.LampCutoffLimit CNNA.PaperEWaiting.CutoffRate CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.ActualWaitUpper
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

def levelQ (l : Bool) : Q := if l then 𝟙 else 𝟘

def threshold (i b e l : Bool) : Quad :=
  (levelQ l+ -(halfQ*(parity b+share e)),offset i)

theorem threshold_value (i b e l : Bool) :
    eval (threshold i b e l)=ofQ (levelQ l)+ -(center i (halfQ*(parity b+share e))) := by
  unfold threshold eval center cA
  rw [ofQ_add,ofQ_neg,neg_add,neg_neg,add_assoc]

theorem share_ne_half (e : Bool) : share e≠halfQ := by
  cases e
  · exact Ne.symm (TOField.ne_of_lt ff_ew_half_facts.2.2)
  · exact early_ne_half

theorem threshold_apart_radius (i b e l : Bool) :
    let d:=eval (threshold i b e l)
    let P:=cA i*cA i+cB i (share e)*cB i (share e)
    d*d<P ∨ P<d*d := by
  dsimp only
  have ne : eval (product (threshold i b e l) (threshold i b e l))≠ofQ (radiusSquared (share e)) :=
    no_tangent i _ _ (share_ne_half e)
  let a:=product (threshold i b e l) (threshold i b e l)
  let c:=qconst (radiusSquared (share e))
  letI := decideLt a c
  letI := decideLt c a
  have h : eval a<eval c ∨ eval c<eval a := by
    by_cases h : eval a<eval c
    · exact Or.inl h
    · by_cases t : eval c<eval a
      · exact Or.inr t
      · have eq:=TreeR.le_antisymm (TreeR.le_of_not_lt t) (TreeR.le_of_not_lt h)
        rw [eval_const] at eq
        exact False.elim (ne eq)
  rw [show eval a=eval (threshold i b e l)*eval (threshold i b e l) from product_eval _ _,
      eval_const,← coeff_radius i (share e)] at h
  exact h

theorem post_gap (i b e l : Bool) (n : TreeN) :
    post i b e n+ -(ofQ (levelQ l)) =
      sig (cA i) (cB i (share e)) (ActualIntervals.block b n)+ -(eval (threshold i b e l)) := by
  rw [threshold_value]
  unfold post profile sig TransverseStability.signal Transverse.signal
  rw [neg_add,neg_neg,add_assoc,add_comm (center i (halfQ*(parity b+share e))),← add_assoc]

theorem level_proximity (i b e l : Bool) (δ : F) (n : TreeN)
    (h : outer i b e n (ofQ (levelQ l)) δ) :
    NearLevel (cA i) (cB i (share e)) (eval (threshold i b e l)) δ b n := by
  have hp := gap_pos h.2.1
  have hh:=TreeR.neg_le_neg (TreeR.le_trans (TreeR.le_of_lt hp) h.2.2)
  rw [neg_zero] at hh
  have ht : Tiny (post i b e n+ -(ofQ (levelQ l))) δ :=
    ⟨TreeR.le_trans hh (TreeR.le_of_lt hp),h.2.2⟩
  rw [post_gap] at ht
  exact ht

variable (p : N) (g : FFLateralSite)

theorem wait_upper_small (j : Child (r248Arity o)) (i b e : Bool) :
    ∃ ε C : F, 𝟘<ε ∧ 𝟘≤C ∧ ∀ (K G : Quad) (m : TreeN)
      (hk : 𝟙<eval K) (hg : 𝟙≤eval G),
      let μ:=cutoff p g K G m hk hg
      μ≤ε → ∀ x : F, Mean (fun n=>waitCode K G i e m (ActualIntervals.block b n)) x → x≤C*μ := by
  let a:=cA i
  let z:=cB i (share e)
  have hP:=coefficient_norm_positive i (share e)
  obtain ⟨ε0,C0,hε0,hC0,h0⟩:=single_level_cover j a z (eval (threshold i b e false)) b hP (threshold_apart_radius i b e false)
  obtain ⟨ε1,C1,hε1,hC1,h1⟩:=single_level_cover j a z (eval (threshold i b e true)) b hP (threshold_apart_radius i b e true)
  obtain ⟨ε,hε,hε0',hε1'⟩:=smaller hε0 hε1
  have hCC:=TreeR.add_le_add hC0 hC1
  rw [zero_add] at hCC
  refine ⟨ε,C0+C1,hε,hCC,?_⟩
  intro K G m hk hg
  let μ:=cutoff p g K G m hk hg
  change μ≤ε→∀ x : F, Mean (fun n=>waitCode K G i e m (ActualIntervals.block b n)) x → x≤(C0+C1)*μ
  intro hμ x hm
  have hμ0:=TreeR.le_of_lt (cutoff_sandwich p g K G m hk hg).1
  have hL:=h0 μ hμ0 (TreeR.le_trans hμ (TreeR.le_of_lt hε0'))
  have hU:=h1 μ hμ0 (TreeR.le_trans hμ (TreeR.le_of_lt hε1'))
  apply TreeR.le_of_not_lt
  intro ht
  apply hL
  rintro ⟨l,hl,hcl⟩
  apply hU
  rintro ⟨r,hr,hcr⟩
  have hbit : ∀ n, waitCode K G i e m (ActualIntervals.block b n)=𝟘 ∨ waitCode K G i e m (ActualIntervals.block b n)=𝟙 :=
    fun n=>(wait_codes p g K G i e m (ActualIntervals.block b n)).elim (fun z=>Or.inl z.1) (fun z=>Or.inr z.1)
  have hc : ∀ n, waitCode K G i e m (ActualIntervals.block b n)=𝟙 → ¬¬anyClosure (l++r) (phaseAt (base b) n) := by
    intro n h
    have hw : waiting p g (eval K) (eval G) (excess i e) m (ActualIntervals.block b n) := by
      rcases wait_codes p g K G i e m (ActualIntervals.block b n) with z|z
      · have eq:=z.1.symm.trans h
        exact False.elim (TreeR.lt_irrefl _ (eq ▸ TreeR.zero_lt_one))
      · exact z.2
    rcases (window_bands p g j K G m hk hg i b e n).2 hw with h|h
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

end CNNA.PaperEWaiting.ActualWaitUpper
