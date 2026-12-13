import Rootless_Global.G346SelectedSubtreeTrace

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSelectedDescendant_or_sideCone (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (x : OmegaNode TreeN.zero)
    (hx : OmegaInCone TreeN.zero root x) :
    OmegaSelectedDescendant root cs x ∨
      ∃ v, OmegaSelectedDescendant root cs v ∧
        ∃ c, ¬ InL c cs ∧ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x := by
  obtain ⟨w, hw⟩ := hx
  rw [← hw]
  clear hw
  induction w with
  | nil => exact Or.inl OmegaSelectedDescendant.origin
  | cons c w ih =>
    change OmegaSelectedDescendant root cs (omegaStep TreeN.zero (omegaDescend TreeN.zero root w) c) ∨
      ∃ v, OmegaSelectedDescendant root cs v ∧
        ∃ d, ¬ InL d cs ∧ OmegaInCone TreeN.zero (omegaStep TreeN.zero v d)
          (omegaStep TreeN.zero (omegaDescend TreeN.zero root w) c)
    cases ih with
    | inl hs =>
      cases hc : memB c cs with
      | true => exact Or.inl (OmegaSelectedDescendant.child hs c ((memB_iff c cs).mp hc))
      | false =>
        refine Or.inr ⟨_, hs, c, ?_, ⟨[], rfl⟩⟩
        intro hm
        rw [(memB_iff c cs).mpr hm] at hc
        cases hc
    | inr hside =>
      obtain ⟨v, hv, d, hd, hcone⟩ := hside
      exact Or.inr ⟨v, hv, d, hd, omega_inCone_step TreeN.zero _ _ c hcone⟩

def OmegaSelectedSideConstant (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (f : OmegaNode TreeN.zero → QStar) : Prop :=
  ∀ v, OmegaSelectedDescendant root cs v → ∀ c, ¬ InL c cs →
    ∀ x, OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x → f x = f v

theorem omegaSelectedDescendant_not_sideCone (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (v : OmegaNode TreeN.zero)
    (hv : OmegaSelectedDescendant root cs v) (c : TreeN) (hc : ¬ InL c cs)
    (x : OmegaNode TreeN.zero) (hx : OmegaSelectedDescendant root cs x) :
    ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x := by
  induction hx with
  | origin =>
    intro h
    have hrv := omegaSelectedDescendant_inCone root cs v hv
    have hvr : OmegaInCone TreeN.zero v root :=
      omegaConfluentCone_trans v (omegaStep TreeN.zero v c) root ⟨[c], rfl⟩ h
    have he : root = v := omegaInCone_antisymm root v hrv hvr
    subst v
    exact omega_not_inCone_child_parent TreeN.zero root c h
  | @child u hu d hd ih =>
    intro h
    cases omega_inCone_step_back_or_root TreeN.zero (omegaStep TreeN.zero v c) u d h with
    | inl hucone => exact ih hucone
    | inr he =>
      have hp := congrArg (omegaParent TreeN.zero) he
      rw [omegaParent_step, omegaParent_step] at hp
      have hi := congrArg (omegaIncoming TreeN.zero) he
      rw [omegaIncoming_step, omegaIncoming_step] at hi
      subst d
      exact hc hd

theorem omegaCoMoving_sideBranch_drop (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (w : OmegaNode TreeN.zero)
    (hw : OmegaSelectedDescendant root cs w) (t : QStar)
    (v : OmegaNode TreeN.zero) (hv : OmegaSelectedDescendant root cs v)
    (c : TreeN) (hc : ¬ InL c cs) (u : OmegaNode TreeN.zero) (d : TreeN)
    (hu : (u = v ∧ d = c) ∨ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :
    omegaEdgeDrop TreeN.zero (omegaCoMovingPotential w cs t) (u, d) = 𝟘 := by
  apply omegaCoMovingPotential_outside_drop
  intro hm
  change (u, d) = (omegaParent TreeN.zero w, omegaIncoming TreeN.zero w) ∨
    InL (u, d) (omegaSiblingEdges w cs) at hm
  have hwout := omegaSelectedDescendant_not_sideCone root cs v hv c hc w hw
  cases hm with
  | inl he =>
    have hp : u = omegaParent TreeN.zero w := congrArg Prod.fst he
    have hi : d = omegaIncoming TreeN.zero w := congrArg Prod.snd he
    apply hwout
    have hchild := omegaStep_parent TreeN.zero w
    cases hu with
    | inl h =>
      obtain ⟨rfl, rfl⟩ := h
      rw [hp, hi, hchild]
      exact ⟨[], rfl⟩
    | inr h =>
      have hs := omega_inCone_step TreeN.zero _ u d h
      rw [hp, hi, hchild] at hs
      exact hs
  | inr he =>
    obtain ⟨i, hi, heq⟩ := inL_mapL_inv he
    have hp : u = w := congrArg Prod.fst heq
    have hd : d = i := congrArg Prod.snd heq
    cases hu with
    | inl h =>
      obtain ⟨hu, hu'⟩ := h
      apply hc
      rw [← hu', hd]
      exact hi
    | inr h =>
      apply hwout
      rw [← hp]
      exact h

theorem omegaCoMoving_sideConstant (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (w : OmegaNode TreeN.zero)
    (hw : OmegaSelectedDescendant root cs w) (t : QStar) :
    OmegaSelectedSideConstant root cs (omegaCoMovingPotential w cs t) := by
  intro v hv c hc x hx
  have first := omegaCoMoving_sideBranch_drop root cs w hw t v hv c hc v c
    (Or.inl ⟨rfl, rfl⟩)
  change omegaCoMovingPotential w cs t v +
    -omegaCoMovingPotential w cs t (omegaStep TreeN.zero v c) = 𝟘 at first
  have hs := (LocalStar.sub_eq_zero_iff _ _).mp first
  obtain ⟨path, hpath⟩ := hx
  rw [← hpath]
  clear hpath
  have hwalk : ∀ path : Word TreeN,
      omegaCoMovingPotential w cs t
        (omegaDescend TreeN.zero (omegaStep TreeN.zero v c) path) =
      omegaCoMovingPotential w cs t (omegaStep TreeN.zero v c) := by
    intro path
    induction path with
    | nil => rfl
    | cons d ds ih =>
      change omegaCoMovingPotential w cs t
        (omegaStep TreeN.zero (omegaDescend TreeN.zero (omegaStep TreeN.zero v c) ds) d) = _
      have hdrop := omegaCoMoving_sideBranch_drop root cs w hw t v hv c hc
        (omegaDescend TreeN.zero (omegaStep TreeN.zero v c) ds) d
        (Or.inr ⟨ds, rfl⟩)
      change omegaCoMovingPotential w cs t
        (omegaDescend TreeN.zero (omegaStep TreeN.zero v c) ds) +
        -omegaCoMovingPotential w cs t
          (omegaStep TreeN.zero (omegaDescend TreeN.zero (omegaStep TreeN.zero v c) ds) d) = 𝟘 at hdrop
      exact ((LocalStar.sub_eq_zero_iff _ _).mp hdrop).symm.trans ih
  exact (hwalk path).trans hs.symm

theorem omegaFiniteCoMoving_sideConstant (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (moves : List OmegaCoMovingMove)
    (hMoves : ∀ m, InL m moves → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs) :
    OmegaSelectedSideConstant root cs (omegaFiniteCoMovingPotential moves) := by
  intro v hv c hc x hx
  unfold omegaFiniteCoMovingPotential
  apply sumL_congr
  intro m hm
  obtain ⟨hw, hcs⟩ := hMoves m hm
  rw [hcs]
  exact omegaCoMoving_sideConstant root cs m.vertex hw m.amount v hv c hc x hx

theorem omegaSelected_global_eq_of_sideConstant
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (f g : OmegaNode TreeN.zero → QStar)
    (hf : OmegaSelectedSideConstant root cs f) (hg : OmegaSelectedSideConstant root cs g)
    (hSelected : ∀ x, OmegaSelectedDescendant root cs x → f x = g x)
    (hExterior : ∀ x, ¬ OmegaInCone TreeN.zero root x → f x = g x) :
    f = g := by
  funext x
  letI : Decidable (OmegaInCone TreeN.zero root x) := omegaConeDecidable root x
  by_cases hx : OmegaInCone TreeN.zero root x
  · cases omegaSelectedDescendant_or_sideCone root cs x hx with
    | inl h => exact hSelected x h
    | inr h =>
      obtain ⟨v, hv, c, hc, hcone⟩ := h
      rw [hf v hv c hc x hcone, hg v hv c hc x hcone]
      exact hSelected v hv
  · exact hExterior x hx

def omegaSelectedPointMoves (cs : List TreeN) (hcs : NodupL cs)
    (vertices : List (OmegaNode TreeN.zero)) (f : OmegaNode TreeN.zero → QStar) :
    List OmegaCoMovingMove :=
  mapL (fun v => ⟨v, cs, hcs, f v⟩) vertices

theorem omegaSelectedPointMoves_valid (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (vertices : List (OmegaNode TreeN.zero)) (f : OmegaNode TreeN.zero → QStar)
    (hV : ∀ v, InL v vertices → OmegaSelectedDescendant root cs v) :
    ∀ m, InL m (omegaSelectedPointMoves cs hcs vertices f) →
      OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs := by
  intro m hm
  obtain ⟨v, hv, he⟩ := inL_mapL_inv hm
  rw [he]
  exact ⟨hV v hv, rfl⟩

theorem omegaSelectedPointMoves_at (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (vertices : List (OmegaNode TreeN.zero)) (hnd : NodupL vertices)
    (f : OmegaNode TreeN.zero → QStar)
    (hV : ∀ v, InL v vertices → OmegaSelectedDescendant root cs v)
    (x : OmegaNode TreeN.zero) (hx : OmegaSelectedDescendant root cs x)
    (hmem : InL x vertices) :
    omegaFiniteCoMovingPotential (omegaSelectedPointMoves cs hcs vertices f) x = f x := by
  induction vertices with
  | nil => exact False.elim hmem
  | cons v vs ih =>
    change ¬ InL v vs ∧ NodupL vs at hnd
    change x = v ∨ InL x vs at hmem
    change omegaCoMovingPotential v cs (f v) x +
      omegaFiniteCoMovingPotential (omegaSelectedPointMoves cs hcs vs f) x = f x
    cases hmem with
    | inl he =>
      subst x
      rw [omegaCoMovingPotential_center_value]
      have hz := omegaFiniteCoMoving_selectedSubtree_zero_off_centres root cs hcs
        (omegaSelectedPointMoves cs hcs vs f)
        (omegaSelectedPointMoves_valid root cs hcs vs f (fun y hy => hV y (Or.inr hy)))
        v hx
      have ho : ∀ m, InL m (omegaSelectedPointMoves cs hcs vs f) → v ≠ m.vertex := by
        intro m hm he
        obtain ⟨w, hw, hmw⟩ := inL_mapL_inv hm
        rw [hmw] at he
        exact hnd.1 (by rw [he]; exact hw)
      rw [hz ho, add_zero]
    | inr he =>
      have hne : x ≠ v := by
        intro h
        subst x
        exact hnd.1 he
      rw [omegaCoMoving_selectedSubtree_pointSupport root cs hcs v
        (hV v (Or.inl rfl)) (f v) x hx hne,
        ih hnd.2 (fun y hy => hV y (Or.inr hy)) he, zero_add]

theorem omegaSelectedPointMoves_off (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (vertices : List (OmegaNode TreeN.zero)) (f : OmegaNode TreeN.zero → QStar)
    (hV : ∀ v, InL v vertices → OmegaSelectedDescendant root cs v)
    (x : OmegaNode TreeN.zero) (hx : OmegaSelectedDescendant root cs x)
    (hmem : ¬ InL x vertices) :
    omegaFiniteCoMovingPotential (omegaSelectedPointMoves cs hcs vertices f) x = 𝟘 := by
  apply omegaFiniteCoMoving_selectedSubtree_zero_off_centres root cs hcs
    (omegaSelectedPointMoves cs hcs vertices f)
    (omegaSelectedPointMoves_valid root cs hcs vertices f hV) x hx
  intro m hm he
  obtain ⟨v, hv, hvEq⟩ := inL_mapL_inv hm
  apply hmem
  rw [hvEq] at he
  rw [he]
  exact hv

theorem omegaSelectedPointMoves_outside_root (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (vertices : List (OmegaNode TreeN.zero)) (f : OmegaNode TreeN.zero → QStar)
    (hV : ∀ v, InL v vertices → OmegaSelectedDescendant root cs v)
    (x : OmegaNode TreeN.zero) (hx : ¬ OmegaInCone TreeN.zero root x) :
    omegaFiniteCoMovingPotential (omegaSelectedPointMoves cs hcs vertices f) x = 𝟘 := by
  unfold omegaFiniteCoMovingPotential
  apply sumL_eq_zero
  intro m hm
  obtain ⟨v, hv, he⟩ := inL_mapL_inv hm
  rw [he]
  apply omegaCoMovingPotential_outsideCone_zero
  intro hc
  exact hx (omegaConfluentCone_trans root v x
    (omegaSelectedDescendant_inCone root cs v (hV v hv)) hc)

theorem omegaSelectedPointMoves_match_selected (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (vertices : List (OmegaNode TreeN.zero)) (hnd : NodupL vertices)
    (f : OmegaNode TreeN.zero → QStar)
    (hV : ∀ v, InL v vertices → OmegaSelectedDescendant root cs v)
    (hzero : ∀ x, OmegaSelectedDescendant root cs x → ¬ InL x vertices → f x = 𝟘)
    (x : OmegaNode TreeN.zero) (hx : OmegaSelectedDescendant root cs x) :
    omegaFiniteCoMovingPotential (omegaSelectedPointMoves cs hcs vertices f) x = f x := by
  cases hmem : memB x vertices with
  | true =>
    exact omegaSelectedPointMoves_at root cs hcs vertices hnd f hV x hx
      ((memB_iff x vertices).mp hmem)
  | false =>
    have hnot : ¬ InL x vertices := by
      intro h
      rw [(memB_iff x vertices).mpr h] at hmem
      cases hmem
    rw [omegaSelectedPointMoves_off root cs hcs vertices f hV x hx hnot, hzero x hx hnot]

theorem omegaSelectedPointMoves_representation (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (vertices : List (OmegaNode TreeN.zero)) (hnd : NodupL vertices)
    (f : OmegaNode TreeN.zero → QStar)
    (hV : ∀ v, InL v vertices → OmegaSelectedDescendant root cs v)
    (hzero : ∀ x, OmegaSelectedDescendant root cs x → ¬ InL x vertices → f x = 𝟘)
    (hside : OmegaSelectedSideConstant root cs f)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → f x = 𝟘) :
    f = omegaFiniteCoMovingPotential (omegaSelectedPointMoves cs hcs vertices f) := by
  apply omegaSelected_global_eq_of_sideConstant root cs f _ hside
    (omegaFiniteCoMoving_sideConstant root cs _
      (omegaSelectedPointMoves_valid root cs hcs vertices f hV))
  · intro x hx
    exact (omegaSelectedPointMoves_match_selected root cs hcs vertices hnd f hV hzero x hx).symm
  · intro x hx
    rw [hout x hx, omegaSelectedPointMoves_outside_root root cs hcs vertices f hV x hx]

theorem omegaFiniteCoMoving_intrinsic_iff (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (f : OmegaNode TreeN.zero → QStar) :
    (∃ moves : List OmegaCoMovingMove,
      (∀ m, InL m moves → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs) ∧
      f = omegaFiniteCoMovingPotential moves) ↔
    ((∀ x, ¬ OmegaInCone TreeN.zero root x → f x = 𝟘) ∧
      OmegaSelectedSideConstant root cs f ∧
      ∃ vertices : List (OmegaNode TreeN.zero),
        (∀ v, InL v vertices → OmegaSelectedDescendant root cs v) ∧
        ∀ x, OmegaSelectedDescendant root cs x → ¬ InL x vertices → f x = 𝟘) := by
  constructor
  · intro ⟨moves, hmoves, he⟩
    rw [he]
    refine ⟨?_, omegaFiniteCoMoving_sideConstant root cs moves hmoves, ?_⟩
    · intro x hx
      unfold omegaFiniteCoMovingPotential
      apply sumL_eq_zero
      intro m hm
      apply omegaCoMovingPotential_outsideCone_zero
      intro h
      exact hx (omegaConfluentCone_trans root m.vertex x
        (omegaSelectedDescendant_inCone root cs m.vertex (hmoves m hm).1) h)
    · refine ⟨mapL (fun m : OmegaCoMovingMove => m.vertex) moves, ?_, ?_⟩
      · intro v hv
        obtain ⟨m, hm, heq⟩ := inL_mapL_inv hv
        rw [heq]
        exact (hmoves m hm).1
      · intro x hx hNot
        apply omegaFiniteCoMoving_selectedSubtree_zero_off_centres root cs hcs moves hmoves x hx
        intro m hm heq
        apply hNot
        rw [heq]
        exact inL_mapL (fun m : OmegaCoMovingMove => m.vertex) hm
  · intro ⟨hout, hside, vertices, hV, hzero⟩
    let S := FTree.dedupL vertices
    have hS : ∀ v, InL v S → OmegaSelectedDescendant root cs v := by
      intro v hv
      exact hV v ((FTree.mem_dedupL vertices v).mp hv)
    have hz : ∀ x, OmegaSelectedDescendant root cs x → ¬ InL x S → f x = 𝟘 := by
      intro x hx hn
      exact hzero x hx (fun hm => hn ((FTree.mem_dedupL vertices x).mpr hm))
    refine ⟨omegaSelectedPointMoves cs hcs S f,
      omegaSelectedPointMoves_valid root cs hcs S f hS, ?_⟩
    exact omegaSelectedPointMoves_representation root cs hcs S
      (FTree.nodup_dedupL vertices) f hS hz hside hout

end Rootless
end LocalStar
