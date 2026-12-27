import Phase3_0271.D3ActualProfileBands
import Phase3_0271.D3LevelBands
import Phase3_0271.D3AllContactMean

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.LevelBands
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualProfileBands
open CNNA.PaperEWaiting.CosineBands CNNA.PaperEWaiting.BandAlgebra CNNA.PaperEWaiting.FiniteUnionBounds
open CNNA.PaperEWaiting.LampCutoffLimit CNNA.PaperEWaiting.PhaseArc CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.ActualWaitingMean
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

def preDose (i b e : Bool) (k : TreeN) : F := dose i b (if e then 𝟘 else earlyQ) k
def postDose (i b e : Bool) (k : TreeN) : F := dose i b (share e) k

def OpenLevel (i b e : Bool) (l μ : F) (k : TreeN) : Prop :=
  preDose i b e k<l ∧ l<postDose i b e k ∧ postDose i b e k<l+μ

def ClosedLevel (i b e : Bool) (l μ : F) (k : TreeN) : Prop :=
  preDose i b e k≤l ∧ l≤postDose i b e k ∧ postDose i b e k≤l+μ

theorem level_band (j : Child (r248Arity o)) (i b e half : Bool) (l μ : F) :
    Nonempty (Band half (OpenLevel i b e l μ) (ClosedLevel i b e l μ)) := by
  obtain ⟨A⟩:=actual_dose_pair j i b half (if e then 𝟘 else earlyQ) l
  obtain ⟨B⟩:=actual_dose_pair j i b half (share e) l
  obtain ⟨C⟩:=actual_dose_pair j i b half (share e) (l+μ)
  exact ⟨A.below.and (B.above.and C.below)⟩

def OpenWindow (i b e : Bool) (μ : F) (k : TreeN) : Prop :=
  OpenLevel i b e 𝟘 μ k ∨ OpenLevel i b e 𝟙 μ k

def ClosedWindow (i b e : Bool) (μ : F) (k : TreeN) : Prop :=
  ClosedLevel i b e 𝟘 μ k ∨ ClosedLevel i b e 𝟙 μ k

theorem window_band (j : Child (r248Arity o)) (i b e half : Bool) (μ : F) :
    Nonempty (Band half (OpenWindow i b e μ) (ClosedWindow i b e μ)) := by
  obtain ⟨A⟩:=level_band j i b e half 𝟘 μ
  obtain ⟨B⟩:=level_band j i b e half 𝟙 μ
  exact ⟨A.or B⟩

theorem open_to_inner (i b e : Bool) (l μ : F) (n : TreeN)
    (h : OpenLevel i b e l μ (ActualIntervals.block b n)) : inner i b e n l μ := by
  refine ⟨h.1,h.2.1,?_⟩
  have z:=TreeR.add_lt_add_right (-l) h.2.2
  rw [add_right_comm l,add_neg_cancel,zero_add] at z
  exact z

theorem outer_to_closed (i b e : Bool) (l μ : F) (n : TreeN)
    (h : outer i b e n l μ) : ClosedLevel i b e l μ (ActualIntervals.block b n) := by
  refine ⟨TreeR.le_of_lt h.1,TreeR.le_of_lt h.2.1,?_⟩
  have z:=TreeR.add_le_add_right l h.2.2
  rw [add_assoc,neg_add_cancel,add_zero,add_comm μ] at z
  exact z

def base (b : Bool) : TreeN := if b then s o else o
theorem phase_block (b : Bool) (n : TreeN) : phaseAt (base b) n=D (ActualIntervals.block b n) := by
  cases b
  · change D (o+(n+n))=D (n+n)
    rw [TreeN.zero_add]
  · change D (s o+(n+n))=D (s (n+n))
    rw [TreeN.succ_add,TreeN.zero_add]

variable (p : N) (g : FFLateralSite)
include p g

theorem wait_mean_parity (j : Child (r248Arity o)) (K G : Quad) (m : TreeN)
    (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (i b e : Bool) :
    ∃ a : F, Mean (fun n=>waitCode K G i e m (ActualIntervals.block b n)) a := by
  let μ:=cutoff p g K G m hk hg
  obtain ⟨A⟩:=window_band j i b e false μ
  obtain ⟨B⟩:=window_band j i b e true μ
  let l:=A.list++B.list
  let f:=fun n=>waitCode K G i e m (ActualIntervals.block b n)
  refine ⟨unionMeasure l,arbitrary_union_mean_nn (base b) l f ?_⟩
  intro n
  let k:=ActualIntervals.block b n
  have hf:=wait_codes p g K G i e m k
  have hW:=window_bands p g j K G m hk hg i b e n
  change (f n=𝟘 ∨ f n=𝟙) ∧ (f n=𝟙 → ¬¬anyClosure l (phaseAt (base b) n)) ∧
    (anyInterior l (phaseAt (base b) n)→f n=𝟙)
  refine ⟨hf.elim (fun z=>Or.inl z.1) (fun z=>Or.inr z.1),?_,?_⟩
  · intro h
    have w : waiting p g (eval K) (eval G) (excess i e) m k := by
      rcases hf with z|z
      · have eq:=z.1.symm.trans h
        exact False.elim (TreeR.lt_irrefl _ (eq ▸ TreeR.zero_lt_one))
      · exact z.2
    have w': ClosedWindow i b e μ k := by
      rcases hW.2 w with h|h
      · exact Or.inl (outer_to_closed i b e 𝟘 μ n h)
      · exact Or.inr (outer_to_closed i b e 𝟙 μ n h)
    rw [phase_block]
    rcases TOField.lt_or_le 𝟘 (Y k) with z|z
    · exact nn_map (B.outer k z w') (fun h=>(append_closure _ _ _).2 (Or.inr h))
    · exact nn_map (A.outer k (TOField.not_lt_of_le z) w') (fun h=>(append_closure _ _ _).2 (Or.inl h))
  · intro h
    rw [phase_block] at h
    have h' := (append_interior A.list B.list _).1 h
    have w': OpenWindow i b e μ k :=
      h'.elim (fun t=>(A.inner k t).1) (fun t=>(B.inner k t).1)
    have w : waiting p g (eval K) (eval G) (excess i e) m k := by
      rcases w' with z|z
      · exact hW.1 (Or.inl (open_to_inner i b e 𝟘 μ n z))
      · exact hW.1 (Or.inr (open_to_inner i b e 𝟙 μ n z))
    rcases hf with z|z
    · exact False.elim (z.2 w)
    · exact z.1

theorem wait_mean_full (j : Child (r248Arity o)) (K G : Quad) (m : TreeN)
    (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (i e : Bool) :
    ∃ a : F, Mean (waitCode K G i e m) a := by
  obtain ⟨a,ha⟩:=wait_mean_parity p g j K G m hk hg i false e
  obtain ⟨b,hb⟩:=wait_mean_parity p g j K G m hk hg i true e
  have h : Mean (paired (waitCode K G i e m)) (a+b) := ha.plus hb
  exact ⟨c109Half*(a+b),h.unpair (codes_bdd (wait_codes p g K G i e m))⟩

theorem wait_mean_contact (j : Child (r248Arity o)) (K G : Quad) (m : TreeN)
    (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (i e : Bool) :
    ∃ a : F, 𝟘<a ∧ Mean (fun n=>waitCode K G i e m (AllContactMean.streamIndex i e n)) a := by
  have hm : ∃ a : F, Mean (fun n=>waitCode K G i e m (AllContactMean.streamIndex i e n)) a := by
    cases e
    · exact wait_mean_parity p g j K G m hk hg i true false
    · cases i
      · obtain ⟨a,ha⟩:=wait_mean_parity p g j K G m hk hg false false true
        let f:=fun n=>waitCode K G false true m (ActualIntervals.block false n)
        have hb : Bdd f := fun n=>codes_bdd (wait_codes p g K G false true m) _
        refine ⟨a,ha.replace (K:=𝟙) ?_⟩
        intro n
        have h:=boundary hb (s o) n
        rw [show s o=TreeN.one from rfl,TreeR.natR_one] at h
        change Tiny (total (fun k=>f (s k)) n+ -total f n) 𝟙
        have eq : (fun k=>f (TreeN.one+k))=(fun k=>f (s k)) := by
          funext k
          rw [show TreeN.one=s o from rfl,TreeN.succ_add,TreeN.zero_add]
        rwa [eq] at h
      · exact wait_mean_parity p g j K G m hk hg true true true
  obtain ⟨a,ha⟩:=hm
  exact ⟨a,AllContactMean.every_contact_wait_mean_positive p g j i e K G hk hg m a ha,ha⟩

theorem contact_frequency (j : Child (r248Arity o)) (K G : Quad) (m : TreeN)
    (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (i e : Bool) :
    ∃ a : F, 𝟘<a ∧ TreeR.ConvergesTo
      (average (fun n=>waitCode K G i e m (AllContactMean.streamIndex i e n))) a := by
  obtain ⟨a,ha,hm⟩:=wait_mean_contact p g j K G m hk hg i e
  exact ⟨a,ha,hm.converges⟩

end CNNA.PaperEWaiting.ActualWaitingMean
