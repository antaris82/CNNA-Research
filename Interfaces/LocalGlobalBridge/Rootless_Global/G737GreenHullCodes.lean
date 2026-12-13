import Rootless_Global.G736GreenPathPrefix

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

private theorem r193UpEdges_add (v : OmegaNode TreeN.zero) (m n : TreeN) :
    omegaUpEdges v (m + n) = appL (omegaUpEdges v m)
      (omegaUpEdges (omegaParentIter TreeN.zero v m) n) := by
  induction m generalizing v with
  | nil => rfl
  | cons c m ih =>
    cases c
    change (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
        omegaUpEdges (omegaParent TreeN.zero v) (m + n) =
      (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
        appL (omegaUpEdges (omegaParent TreeN.zero v) m)
          (omegaUpEdges (omegaParentIter TreeN.zero v (TreeN.succ m)) n)
    rw [← omegaParentIter_start_parent, ih]

private theorem r193Certificate_prefix (a t x : OmegaNode TreeN.zero)
    (p : OmegaConfluentPath a t) (q : OmegaConfluentPath a x)
    (h : ∀ e, InL e (appL (omegaUpEdges a q.leftLength) (omegaUpEdges x q.rightLength)) →
      InL e (appL (omegaUpEdges a p.leftLength) (omegaUpEdges t p.rightLength))) :
    r192PathPrefix a t x := by
  intro e he
  apply (omegaComputedPairHullEdges_mem_iff a t e).mpr
  apply (omegaConfluentPath_edge_iff_separating a t p e).mp
  apply h e
  exact (omegaConfluentPath_edge_iff_separating a x q e).mpr
    ((omegaComputedPairHullEdges_mem_iff a x e).mp he)

def r193Position (a t : OmegaNode TreeN.zero) (k : TreeN) : OmegaNode TreeN.zero :=
  let p := omegaComputedConfluentPath a t
  if TreeN.PathLE k p.leftLength then omegaParentIter TreeN.zero a k
  else omegaParentIter TreeN.zero t (TreeN.diff (TreeN.diff p.leftLength k) p.rightLength)

theorem r193Position_spec (a t : OmegaNode TreeN.zero) (k : TreeN)
    (hk : TreeN.PathLE k (omegaComputedDistance a t)) :
    r192PathPrefix a t (r193Position a t k) ∧
      omegaComputedDistance a (r193Position a t k) = k := by
  let p := omegaComputedConfluentPath a t
  change TreeN.PathLE k (p.leftLength + p.rightLength) at hk
  by_cases h : TreeN.PathLE k p.leftLength
  · let x := omegaParentIter TreeN.zero a k
    have hx : r193Position a t k = x := by
      unfold r193Position
      exact ite_eq_left h
    rw [hx]
    let q : OmegaConfluentPath a x := ⟨x,k,TreeN.zero,rfl,rfl,fun _ _ hroot => hroot⟩
    constructor
    · apply r193Certificate_prefix a t x p q
      intro e he
      change InL e (appL (omegaUpEdges a k) []) at he
      rw [appL_nil] at he
      have hL : InL e (omegaUpEdges a p.leftLength) := by
        rw [← TreeN.add_diff h, r193UpEdges_add]
        exact inL_appL_left _ he
      exact inL_appL_left _ hL
    · rw [omegaComputedDistance_certificateIndependent a x q]
      change k + TreeN.zero = k
      exact TreeN.add_zero k
  · have hl : TreeN.PathLE p.leftLength k :=
      (TreeN.le_or_lt p.leftLength k).elim id (fun h' => (h (TreeN.le_of_lt h')).elim)
    let d := TreeN.diff p.leftLength k
    have hd : p.leftLength + d = k := TreeN.add_diff hl
    have hdk : TreeN.PathLE d p.rightLength := by
      apply TreeN.le_of_add_le_add_left (k := p.leftLength)
      rw [hd]
      exact hk
    let j := TreeN.diff d p.rightLength
    have hj : j + d = p.rightLength := by
      rw [TreeN.add_comm j d]
      exact TreeN.add_diff hdk
    let x := omegaParentIter TreeN.zero t j
    have hx : r193Position a t k = x := by
      unfold r193Position
      exact ite_eq_right h
    rw [hx]
    have hxAt : omegaParentIter TreeN.zero x d = p.meet := by
      change omegaParentIter TreeN.zero (omegaParentIter TreeN.zero t j) d = p.meet
      rw [← omegaParentIter_add, hj]
      exact p.rightAt
    let q : OmegaConfluentPath a x := ⟨p.meet,p.leftLength,d,p.leftAt,hxAt,
      fun root ha hroot => p.minimal root ha
        (omegaConfluentCone_trans root x t hroot (omegaParentIter_inCone t j))⟩
    constructor
    · apply r193Certificate_prefix a t x p q
      intro e he
      change InL e (appL (omegaUpEdges a p.leftLength) (omegaUpEdges x d)) at he
      cases inL_appL_cases _ _ he with
      | inl he' => exact inL_appL_left _ he'
      | inr he' =>
        apply inL_appL_right
        rw [← hj, r193UpEdges_add]
        exact inL_appL_right _ he'
    · rw [omegaComputedDistance_certificateIndependent a x q]
      exact hd

structure r193Code (ι : Type) (height : ι → TreeN) where
  terminal : ι
  depth : TreeN
  bounded : TreeN.PathLE depth (height terminal)

def r193CodeRel {ι : Type} (overlap : ι → ι → TreeN) {height : ι → TreeN}
    (u v : r193Code ι height) : Prop :=
  u.depth = v.depth ∧ TreeN.PathLE u.depth (overlap u.terminal v.terminal)

abbrev r193Terminal (B : List (OmegaNode TreeN.zero)) := {t : OmegaNode TreeN.zero // InL t B}

abbrev r193HullCode (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero)) :=
  r193Code (r193Terminal B) (fun t => r190CommonAnchorEdges a t.val t.val)

def r193HullRel (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero)) :
    r193HullCode a B → r193HullCode a B → Prop :=
  r193CodeRel (fun s t => r190CommonAnchorEdges a s.val t.val)

def r193CodeValue (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (u : r193HullCode a B) : OmegaNode TreeN.zero := r193Position a u.terminal.val u.depth

theorem r193CodeValue_spec (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (u : r193HullCode a B) : r192PathPrefix a u.terminal.val (r193CodeValue a B u) ∧
      omegaComputedDistance a (r193CodeValue a B u) = u.depth := by
  have hb := u.bounded
  change TreeN.PathLE u.depth (r190CommonAnchorEdges a u.terminal.val u.terminal.val) at hb
  rw [r190CommonAnchorEdges_diagonal] at hb
  exact r193Position_spec a u.terminal.val u.depth hb

theorem r193CodeValue_eq_iff (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (u v : r193HullCode a B) : r193CodeValue a B u = r193CodeValue a B v ↔ r193HullRel a B u v := by
  have hu := r193CodeValue_spec a B u
  have hv := r193CodeValue_spec a B v
  have h := r192Prefix_code_eq a u.terminal.val v.terminal.val _ _ hu.1 hv.1
  rw [hu.2, hv.2] at h
  exact h

theorem r193HullRel_equivalence (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero)) :
    Equivalence (r193HullRel a B) := by
  constructor
  · intro u
    exact (r193CodeValue_eq_iff a B u u).mp rfl
  · intro u v h
    exact (r193CodeValue_eq_iff a B v u).mp ((r193CodeValue_eq_iff a B u v).mpr h).symm
  · intro u v w huv hvw
    exact (r193CodeValue_eq_iff a B u w).mp
      (((r193CodeValue_eq_iff a B u v).mpr huv).trans ((r193CodeValue_eq_iff a B v w).mpr hvw))

abbrev r193HullQuot (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero)) :=
  Quot (r193HullRel a B)

def r193HullEval (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero)) :
    r193HullQuot a B → OmegaNode TreeN.zero :=
  Quot.lift (r193CodeValue a B) (fun u v h => (r193CodeValue_eq_iff a B u v).mpr h)

theorem r193HullEval_injective (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero)) :
    Function.Injective (r193HullEval a B) := by
  intro u v
  induction u using Quot.inductionOn with
  | _ u =>
    induction v using Quot.inductionOn with
    | _ v =>
      intro h
      exact Quot.sound ((r193CodeValue_eq_iff a B u v).mp h)

def r193HullNode (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (x : OmegaNode TreeN.zero) : Prop := ∃ t, InL t B ∧ r192PathPrefix a t x

theorem r193HullEval_image (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (x : OmegaNode TreeN.zero) : (∃ q, r193HullEval a B q = x) ↔ r193HullNode a B x := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h
    subst x
    induction q using Quot.inductionOn with
    | _ u => exact ⟨u.terminal.val,u.terminal.property,(r193CodeValue_spec a B u).1⟩
  · intro h
    obtain ⟨t,ht,hx⟩ := h
    have hb := r192PathPrefix_depth_le a t x hx
    rw [← r190CommonAnchorEdges_diagonal a t] at hb
    let u : r193HullCode a B := ⟨⟨t,ht⟩,omegaComputedDistance a x,hb⟩
    refine ⟨Quot.mk _ u, ?_⟩
    change r193CodeValue a B u = x
    have hu := r193CodeValue_spec a B u
    apply (r192Prefix_code_eq a t t _ x hu.1 hx).mpr
    refine ⟨hu.2, ?_⟩
    rw [hu.2]
    exact hb

end Rootless
end LocalStar
