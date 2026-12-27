import Phase3_0271.D3RealLattice
import Phase3_0271.D3ArcIntervals

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperELag CNNA.PaperELagCoding CNNA.PaperEWaiting CNNA.PaperEWaiting.PhaseArc
open CNNA.PaperEWaiting.ArcIntervals CNNA.PaperEWaiting.RealLattice
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.StepCuts

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

inductive StepCut where
  | start
  | finish
  | arc (k : TreeN)

def StepCut.value : StepCut→F
  | .start => 𝟘
  | .finish => 𝟙
  | .arc k => 𝟙+ -D (s k)

def StepCut.code (j : TreeN) : StepCut→TreeN→F
  | .start => fun _=>𝟙
  | .finish => fun _=>𝟘
  | .arc k => rotateCode j k

private theorem neglt {a b : F} (h : a<b) : -b< -a := by
  have t:=TreeR.add_lt_add_right (-b) h
  rw [add_neg_cancel] at t
  have z:=TreeR.add_lt_add_right (-a) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

private theorem comp_lt {x y : F} (h : x<y) : 𝟙+ -y<𝟙+ -x := by
  have t:=TreeR.add_lt_add_right 𝟙 (neglt h)
  rwa [add_comm (-y),add_comm (-x)] at t

private theorem comp_zero {x : F} (h : x<𝟙) : 𝟘<𝟙+ -x := gap_pos h

private theorem comp_one {x : F} (h : 𝟘<x) : 𝟙+ -x<𝟙 := by
  have t:=neglt h
  rw [neg_zero] at t
  have z:=TreeR.add_lt_add_right 𝟙 t
  rwa [zero_add,add_comm (-x)] at z

theorem cut_range (c : StepCut) : 𝟘≤c.value ∧ c.value≤𝟙 := by
  cases c with
  | start => exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
  | finish => exact ⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩
  | arc k => exact ⟨TreeR.le_of_lt (comp_zero (d_lt k)),TreeR.le_of_lt (comp_one (d_pos k))⟩

theorem cut_mean (j : TreeN) (c : StepCut) : Mean (c.code j) (𝟙+ -c.value) := by
  cases c with
  | start => simp only [StepCut.code,StepCut.value,neg_zero,add_zero]; exact Mean.const _
  | finish => simp only [StepCut.code,StepCut.value,add_neg_cancel]; exact Mean.const _
  | arc k =>
    unfold StepCut.code StepCut.value
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    exact orbit_arc_mean j k

theorem cut_spec (j : TreeN) (c : StepCut) (n : TreeN) :
    (c.code j n=𝟘 ∧ phaseAt j n≤c.value) ∨ (c.code j n=𝟙 ∧ c.value≤phaseAt j n) := by
  cases c with
  | start => exact Or.inr ⟨rfl,(d_range _).1⟩
  | finish => exact Or.inl ⟨rfl,(d_range _).2⟩
  | arc k =>
    rcases (orbit_arc j k).sector n with t|t
    · left
      refine ⟨t.1,?_⟩
      have z:=TreeR.add_le_add_right (-D (s k)) t.2
      rw [add_assoc,add_neg_cancel,add_zero] at z
      exact z
    · right
      refine ⟨t.1,?_⟩
      have z:=TreeR.add_le_add_right (-D (s k)) t.2
      rw [add_assoc,add_neg_cancel,add_zero] at z
      exact z

theorem cut_bit (j : TreeN) (c : StepCut) (n : TreeN) : c.code j n=𝟘 ∨ c.code j n=𝟙 :=
  (cut_spec j c n).elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)

theorem cut_zero (j : TreeN) (c : StepCut) (n : TreeN) (h : phaseAt j n<c.value) :
    c.code j n=𝟘 := by
  rcases cut_spec j c n with z|z
  · exact z.1
  · exact False.elim (TreeR.not_lt_of_le z.2 h)

theorem cut_one (j : TreeN) (c : StepCut) (n : TreeN) (h : c.value<phaseAt j n) :
    c.code j n=𝟙 := by
  rcases cut_spec j c n with z|z
  · exact False.elim (TreeR.not_lt_of_le z.2 h)
  · exact z.1

theorem cut_zero_bound (j : TreeN) (c : StepCut) (n : TreeN) (h : c.code j n=𝟘) :
    phaseAt j n≤c.value := by
  rcases cut_spec j c n with z|z
  · exact z.2
  · have e:=h.symm.trans z.1
    exact False.elim (TreeR.lt_irrefl _ (e ▸ TreeR.zero_lt_one))

theorem cut_one_bound (j : TreeN) (c : StepCut) (n : TreeN) (h : c.code j n=𝟙) :
    c.value≤phaseAt j n := by
  rcases cut_spec j c n with z|z
  · have e:=z.1.symm.trans h
    exact False.elim (TreeR.lt_irrefl _ (e ▸ TreeR.zero_lt_one))
  · exact z.2

theorem interval_from_cuts (j : TreeN) (L U : StepCut) (h : L.value<U.value) :
    let f:=fun n=>L.code j n+ -(U.code j n)
    intervalCode j f L.value U.value ∧ Mean f (U.value+ -L.value) := by
  have m:=(cut_mean j L).plus (cut_mean j U).negate
  rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm] at m
  refine ⟨?_,m⟩
  intro n
  change (L.code j n+ -(U.code j n)=𝟘 ∨ L.code j n+ -(U.code j n)=𝟙) ∧
    (L.code j n+ -(U.code j n)=𝟙 → L.value≤phaseAt j n ∧ phaseAt j n≤U.value) ∧
    (L.value<phaseAt j n → phaseAt j n<U.value → L.code j n+ -(U.code j n)=𝟙)
  have hb:=cut_bit j L n
  have hc:=cut_bit j U n
  refine ⟨?_,?_,?_⟩
  · rcases hb with b|b <;> rcases hc with c|c
    · left; rw [b,c,neg_zero,add_zero]
    · exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans (cut_one_bound j U n c) (cut_zero_bound j L n b)) h)
    · right; rw [b,c,neg_zero,add_zero]
    · left; rw [b,c,add_neg_cancel]
  · intro q
    rcases hb with b|b <;> rcases hc with c|c
    · rw [b,c,neg_zero,add_zero] at q
      exact False.elim (TreeR.lt_irrefl _ (q ▸ TreeR.zero_lt_one))
    · exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans (cut_one_bound j U n c) (cut_zero_bound j L n b)) h)
    · exact ⟨cut_one_bound j L n b,cut_zero_bound j U n c⟩
    · rw [b,c,add_neg_cancel] at q
      exact False.elim (TreeR.lt_irrefl _ (q ▸ TreeR.zero_lt_one))
  · intro a b
    rw [cut_one j L n a,cut_zero j U n b,neg_zero,add_zero]

theorem dense_cuts {x y : F} (hx : 𝟘≤x) (hxy : x<y) (hy : y≤𝟙) :
    ∃ c : StepCut, x<c.value ∧ c.value<y := by
  obtain ⟨z,hz,hz'⟩:=TreeR.exists_rat_between hxy
  let r:=ofQ z
  have hr : 𝟘<r:=TreeR.lt_of_le_of_lt hx hz
  have hr' : r<𝟙:=TreeR.lt_of_lt_of_le hz' hy
  have hl : 𝟘≤𝟙+ -y := by
    have t:=TreeR.add_le_add_right (-y) hy
    rwa [add_neg_cancel] at t
  have hh : 𝟙+ -y<𝟙+ -r:=comp_lt hz'
  have hhi : 𝟙+ -r<𝟙:=comp_one hr
  obtain ⟨k,hk,hk'⟩:=aperiodic.dense hl hh hhi
  let c:=StepCut.arc (k+s k)
  have eq : D (s (k+s k))=stride k := by unfold stride; rw [TreeN.succ_add]
  have e : c.value=𝟙+ -stride k:=by change 𝟙+ -D (s (k+s k))=𝟙+ -stride k; rw [eq]
  have hx': x<c.value := by
    rw [e]
    have t:=comp_lt hk'
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add] at t
    exact TreeR.lt_trans hz t
  have hy': c.value<y := by
    rw [e]
    have t:=comp_lt hk
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add] at t
    exact t
  exact ⟨c,hx',hy'⟩

theorem lower_cut (x ε : F) (hx : 𝟘≤x) (hx' : x≤𝟙) (he : 𝟘<ε) :
    ∃ c : StepCut, x+ -ε<c.value ∧ (c.value<x ∨ c=.start) ∧ c.value≤x := by
  rcases TreeR.lt_cotrans x he with h|h
  · obtain ⟨δ,hδ,hδx,hδε⟩:=smaller h he
    have hl:𝟘≤x+ -δ:=TreeR.le_of_lt (gap_pos hδx)
    have hh:x+ -δ<x := by
      have t:=neglt hδ
      rw [neg_zero] at t
      have q:=TreeR.add_lt_add_right x t
      rwa [zero_add,add_comm (-δ)] at q
    obtain ⟨c,hc,hc'⟩:=dense_cuts hl hh hx'
    have t:=TreeR.add_lt_add_right x (neglt hδε)
    rw [add_comm (-ε),add_comm (-δ)] at t
    exact ⟨c,TreeR.lt_trans t hc,Or.inl hc',TreeR.le_of_lt hc'⟩
  · have t:=TreeR.add_lt_add_right (-ε) h
    rw [add_neg_cancel] at t
    exact ⟨.start,t,Or.inr rfl,hx⟩

theorem upper_cut (x ε : F) (hx : 𝟘≤x) (hx' : x≤𝟙) (he : 𝟘<ε) :
    ∃ c : StepCut, c.value<x+ε ∧ (x<c.value ∨ c=.finish) ∧ x≤c.value := by
  rcases TreeR.lt_cotrans (𝟙+ -x) he with h|h
  · obtain ⟨δ,hδ,hδx,hδε⟩:=smaller h he
    have hh:x<x+δ:=above hδ
    have hhi:x+δ<𝟙 := by
      have t:=TreeR.add_lt_add_right x hδx
      rwa [add_comm δ x,add_assoc,neg_add_cancel,add_zero] at t
    obtain ⟨c,hc,hc'⟩:=dense_cuts hx hh (TreeR.le_of_lt hhi)
    have t:=TreeR.add_lt_add_right x hδε
    rw [add_comm δ x,add_comm ε x] at t
    exact ⟨c,TreeR.lt_trans hc' t,Or.inl hc,TreeR.le_of_lt hc⟩
  · have t:=TreeR.add_lt_add_right x h
    rw [add_assoc,neg_add_cancel,add_zero,add_comm ε x] at t
    exact ⟨.finish,t,Or.inr rfl,hx'⟩

end CNNA.PaperEWaiting.StepCuts
