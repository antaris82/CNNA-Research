import TreeNumbers.PathIntegers
import PrimitiveTree.FiniteChild
import PrimitiveTree.FiniteWords
import TreeFoundation.InfiniteRays

namespace LocalStar
namespace Rootless

inductive Node (b : TreeN) (axis : Child b) : Type where
  | spine (z : TreeZ) : Node b axis
  | side (z : TreeZ) (c : Child b) (off : c ≠ axis)
      (w : Word (Child b)) : Node b axis

variable {b : TreeN}

private theorem right_cancel_one (z : TreeZ) :
    (z + TreeZ.oneZ) + -TreeZ.oneZ = z := by
  calc
    (z + TreeZ.oneZ) + -TreeZ.oneZ =
        z + (TreeZ.oneZ + -TreeZ.oneZ) :=
      TreeZ.add_assoc' z TreeZ.oneZ (-TreeZ.oneZ)
    _ = z + TreeZ.zeroZ := by
      rw [TreeZ.add_comm' TreeZ.oneZ (-TreeZ.oneZ), TreeZ.neg_add_cancel']
    _ = z := by
      rw [TreeZ.add_comm' z TreeZ.zeroZ, TreeZ.zero_add']

private theorem left_cancel_one (z : TreeZ) :
    (z + -TreeZ.oneZ) + TreeZ.oneZ = z := by
  calc
    (z + -TreeZ.oneZ) + TreeZ.oneZ =
        z + (-TreeZ.oneZ + TreeZ.oneZ) :=
      TreeZ.add_assoc' z (-TreeZ.oneZ) TreeZ.oneZ
    _ = z + TreeZ.zeroZ := by rw [TreeZ.neg_add_cancel']
    _ = z := by
      rw [TreeZ.add_comm' z TreeZ.zeroZ, TreeZ.zero_add']

/-- One primitive outward edge. The spine direction is a *chosen coordinate*, not
    an intrinsic distinguished direction of the graph. -/
def step (axis : Child b) : Node b axis → Child b → Node b axis
  | .spine z, c =>
      if h : c = axis then .spine (z + TreeZ.oneZ) else .side z c h []
  | .side z d hd w, c => .side z d hd (c :: w)

/-- The unique incoming primitive edge of a vertex, expressed by its parent. -/
def parent (axis : Child b) : Node b axis → Node b axis
  | .spine z => .spine (z + -TreeZ.oneZ)
  | .side z _ _ [] => .spine z
  | .side z d hd (_ :: w) => .side z d hd w

/-- Label of the incoming primitive edge. -/
def incoming (axis : Child b) : Node b axis → Child b
  | .spine _ => axis
  | .side _ d _ [] => d
  | .side _ _ _ (c :: _) => c

theorem parent_step (axis : Child b) (v : Node b axis) (c : Child b) :
    parent axis (step axis v c) = v := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · simp only [step, dite_eq_left h, parent, right_cancel_one]
      · simp only [step, dite_eq_right h, parent]
  | side z d hd w => rfl

theorem incoming_step (axis : Child b) (v : Node b axis) (c : Child b) :
    incoming axis (step axis v c) = c := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · subst c
        change incoming axis
          (if h : axis = axis then Node.spine (z + TreeZ.oneZ)
           else Node.side z axis h []) = axis
        rw [dite_eq_left (Eq.refl axis)]
        rfl
      · simp only [step, dite_eq_right h, incoming]
  | side z d hd w => rfl

theorem step_parent (axis : Child b) (v : Node b axis) :
    step axis (parent axis v) (incoming axis v) = v := by
  cases v with
  | spine z =>
      change
        (if h : axis = axis then
            Node.spine ((z + -TreeZ.oneZ) + TreeZ.oneZ)
         else
            Node.side (z + -TreeZ.oneZ) axis h []) =
          Node.spine z
      rw [dite_eq_left (Eq.refl axis), left_cancel_one]
  | side z c hc w =>
      cases w with
      | nil => simp only [parent, incoming, step, dite_eq_right hc]
      | cons d w => rfl

theorem every_vertex_has_parent (axis : Child b) (v : Node b axis) :
    ∃ p : Node b axis, ∃ c : Child b, step axis p c = v :=
  ⟨parent axis v, incoming axis v, step_parent axis v⟩

theorem child_edge_unique (axis : Child b)
    {v w : Node b axis} {c d : Child b}
    (h : step axis v c = step axis w d) : v = w ∧ c = d := by
  constructor
  · have hp := congrArg (parent axis) h
    simpa only [parent_step] using hp
  · have hc := congrArg (incoming axis) h
    simpa only [incoming_step] using hc

/-- A finite word specifies *successive primitive edges*, never an already
    Schur-reduced operator. -/
def descend (axis : Child b) (v : Node b axis) :
    Word (Child b) → Node b axis
  | [] => v
  | c :: w => step axis (descend axis v w) c

theorem descend_root (axis : Child b) (v : Node b axis) :
    descend axis v [] = v := rfl

theorem descend_cons (axis : Child b) (v : Node b axis)
    (c : Child b) (w : Word (Child b)) :
    descend axis v (c :: w) = step axis (descend axis v w) c := rfl


private theorem ofN_succ (n : TreeN) :
    TreeZ.ofN (TreeN.succ n) = TreeZ.ofN n + TreeZ.oneZ := by
  calc
    TreeZ.ofN (TreeN.succ n) = TreeZ.ofN (TreeN.one + n) := rfl
    _ = TreeZ.ofN TreeN.one + TreeZ.ofN n := TreeZ.ofN_add TreeN.one n
    _ = TreeZ.ofN n + TreeZ.oneZ := by
      rw [TreeZ.add_comm' (TreeZ.ofN TreeN.one) (TreeZ.ofN n)]
      rfl

def height (axis : Child b) : Node b axis → TreeZ
  | .spine z => z
  | .side z _ _ w => z + TreeZ.ofN (TreeN.succ (Word.depth w))

theorem height_step (axis : Child b) (v : Node b axis) (c : Child b) :
    height axis (step axis v c) = height axis v + TreeZ.oneZ := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · subst c
        change height axis
          (if h : axis = axis then Node.spine (z + TreeZ.oneZ)
           else Node.side z axis h []) = z + TreeZ.oneZ
        rw [dite_eq_left (Eq.refl axis)]
        rfl
      · change height axis
          (if h : c = axis then Node.spine (z + TreeZ.oneZ)
           else Node.side z c h []) = z + TreeZ.oneZ
        rw [dite_eq_right h]
        rfl
  | side z d hd w =>
      change z + TreeZ.ofN (TreeN.succ (TreeN.succ (Word.depth w))) =
        (z + TreeZ.ofN (TreeN.succ (Word.depth w))) + TreeZ.oneZ
      rw [ofN_succ]
      exact (TreeZ.add_assoc' z
        (TreeZ.ofN (TreeN.succ (Word.depth w))) TreeZ.oneZ).symm

theorem height_descend (axis : Child b) (v : Node b axis)
    (w : Word (Child b)) :
    height axis (descend axis v w) =
      height axis v + TreeZ.ofN (Word.depth w) := by
  induction w with
  | nil =>
      change height axis v = height axis v + TreeZ.ofN TreeN.zero
      rw [TreeZ.ofN_zero, CSR.add_zero]
  | cons c w ih =>
      change height axis (step axis (descend axis v w) c) =
        height axis v + TreeZ.ofN (TreeN.succ (Word.depth w))
      rw [height_step, ih, ofN_succ, TreeZ.add_assoc']

theorem no_forward_cycle (axis : Child b) (v : Node b axis)
    (w : Word (Child b)) (h : descend axis v w = v) : w = [] := by
  have hh : height axis v + TreeZ.ofN (Word.depth w) = height axis v := by
    have he := congrArg (height axis) h
    rw [height_descend] at he
    exact he
  have hz : TreeZ.ofN (Word.depth w) = (𝟘 : TreeZ) := by
    apply CRing.add_left_cancel (a := height axis v)
    rw [CSR.add_zero]
    exact hh
  have hd : Word.depth w = TreeN.zero :=
    TreeZ.ofN_injective (hz.trans (TreeZ.ofN_zero).symm)
  cases w with
  | nil => rfl
  | cons c w =>
      exact (TreeN.succ_ne_zero (Word.depth w) hd).elim

theorem descend_injective (axis : Child b) (v : Node b axis) :
    ∀ w₁ w₂ : Word (Child b),
      descend axis v w₁ = descend axis v w₂ → w₁ = w₂ := by
  intro w₁
  induction w₁ with
  | nil =>
      intro w₂ h
      cases w₂ with
      | nil => rfl
      | cons d t =>
          have hc : descend axis v (d :: t) = v := h.symm
          have he := no_forward_cycle axis v (d :: t) hc
          cases he
  | cons c w ih =>
      intro w₂ h
      cases w₂ with
      | nil =>
          have hc : descend axis v (c :: w) = v := h
          have he := no_forward_cycle axis v (c :: w) hc
          cases he
      | cons d t =>
          have hp : descend axis v w = descend axis v t ∧ c = d :=
            child_edge_unique axis h
          have ht : w = t := ih t hp.1
          cases ht
          cases hp.2
          rfl

/-- Iteration toward the selected negative end, with the existing unary
    TreeN as iteration counter. -/
def parentIter (axis : Child b) : TreeN → Node b axis → Node b axis
  | [], v => v
  | _ :: n, v => parentIter axis n (parent axis v)

theorem parentIter_descend (axis : Child b) (v : Node b axis)
    (w : Word (Child b)) :
    parentIter axis (Word.depth w) (descend axis v w) = v := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change parentIter axis (Word.depth w)
        (parent axis (step axis (descend axis v w) c)) = v
      rw [parent_step]
      exact ih

theorem side_reaches_spine (axis : Child b) (z : TreeZ)
    (c : Child b) (hc : c ≠ axis) (w : Word (Child b)) :
    parentIter axis (TreeN.succ (Word.depth w))
      (.side z c hc w) = Node.spine z := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      change parentIter axis (TreeN.succ (Word.depth w))
        (.side z c hc w) = Node.spine z
      exact ih

/-- Translate the auxiliary spine origin by a tree integer. -/
def translate (axis : Child b) (t : TreeZ) : Node b axis → Node b axis
  | .spine z => .spine (z + t)
  | .side z c hc w => .side (z + t) c hc w

theorem translate_step (axis : Child b) (t : TreeZ)
    (v : Node b axis) (c : Child b) :
    translate axis t (step axis v c) =
      step axis (translate axis t v) c := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · simp only [step, dite_eq_left h, translate]
        congr 1
        calc
          (z + TreeZ.oneZ) + t = z + (TreeZ.oneZ + t) :=
            TreeZ.add_assoc' z TreeZ.oneZ t
          _ = z + (t + TreeZ.oneZ) := by
            rw [TreeZ.add_comm' TreeZ.oneZ t]
          _ = (z + t) + TreeZ.oneZ :=
            (TreeZ.add_assoc' z t TreeZ.oneZ).symm
      · simp only [step, dite_eq_right h, translate]
  | side z d hd w => rfl

theorem translate_descend (axis : Child b) (t : TreeZ)
    (v : Node b axis) (w : Word (Child b)) :
    translate axis t (descend axis v w) =
      descend axis (translate axis t v) w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change translate axis t (step axis (descend axis v w) c) =
        step axis (descend axis (translate axis t v) w) c
      rw [translate_step, ih]

/-- A forward ray chooses an origin vertex and a primitive child at each
    TreeN-indexed step. Equality of such records is NOT equality of ends. -/
structure ForwardRay (b : TreeN) (axis : Child b) where
  start : Node b axis
  symbols : RayFinite b

def rayAt (axis : Child b) (r : ForwardRay b axis) (n : TreeN) :
    Node b axis :=
  descend axis r.start (Ray.prefixAt r.symbols n)

theorem rayAt_step (axis : Child b) (r : ForwardRay b axis)
    (n : TreeN) :
    rayAt axis r (TreeN.succ n) =
      step axis (rayAt axis r n) (r.symbols n) := by
  unfold rayAt
  rw [Ray.prefixAt_succ]
  rfl

inductive EdgeReach (axis : Child b) : Node b axis → Node b axis → Prop where
  | refl (v : Node b axis) : EdgeReach axis v v
  | forward (v : Node b axis) (c : Child b) :
      EdgeReach axis v (step axis v c)
  | reverse {u v : Node b axis} :
      EdgeReach axis u v → EdgeReach axis v u
  | trans {u v w : Node b axis} :
      EdgeReach axis u v → EdgeReach axis v w → EdgeReach axis u w

theorem spine_forward (axis : Child b) (z : TreeZ) :
    EdgeReach axis (Node.spine z) (Node.spine (z + TreeZ.oneZ)) := by
  have hs : step axis (Node.spine z) axis = Node.spine (z + TreeZ.oneZ) := by
    change (if h : axis = axis then Node.spine (z + TreeZ.oneZ)
      else Node.side z axis h []) = Node.spine (z + TreeZ.oneZ)
    rw [dite_eq_left (Eq.refl axis)]
  rw [← hs]
  exact EdgeReach.forward (Node.spine z) axis

theorem spine_forward_many (axis : Child b) (z : TreeZ) (n : TreeN) :
    EdgeReach axis (Node.spine z) (Node.spine (z + TreeZ.ofN n)) := by
  induction n with
  | nil =>
      change EdgeReach axis (Node.spine z)
        (Node.spine (z + TreeZ.ofN TreeN.zero))
      rw [TreeZ.ofN_zero, CSR.add_zero]
      exact EdgeReach.refl _
  | cons c n ih =>
      cases c
      change EdgeReach axis (Node.spine z)
        (Node.spine (z + TreeZ.ofN (TreeN.succ n)))
      rw [ofN_succ, ← TreeZ.add_assoc']
      exact EdgeReach.trans ih (spine_forward axis (z + TreeZ.ofN n))

private theorem cancel_negative_ofN (z : TreeZ) (n : TreeN) :
    (z + -TreeZ.ofN n) + TreeZ.ofN n = z := by
  calc
    (z + -TreeZ.ofN n) + TreeZ.ofN n =
        z + (-TreeZ.ofN n + TreeZ.ofN n) :=
      TreeZ.add_assoc' z (-TreeZ.ofN n) (TreeZ.ofN n)
    _ = z + TreeZ.zeroZ := by rw [TreeZ.neg_add_cancel']
    _ = z := by rw [TreeZ.add_comm' z TreeZ.zeroZ, TreeZ.zero_add']

theorem spine_backward_many (axis : Child b) (z : TreeZ) (n : TreeN) :
    EdgeReach axis (Node.spine z) (Node.spine (z + -TreeZ.ofN n)) := by
  have hr := spine_forward_many axis (z + -TreeZ.ofN n) n
  rw [cancel_negative_ofN] at hr
  exact EdgeReach.reverse hr

theorem origin_reaches_spine (axis : Child b) (z : TreeZ) :
    EdgeReach axis (Node.spine TreeZ.zeroZ) (Node.spine z) := by
  induction z using TreeZ.ind_mk with
  | h m n =>
      have hp := spine_forward_many axis TreeZ.zeroZ m
      rw [TreeZ.zero_add'] at hp
      have hn := spine_backward_many axis (TreeZ.ofN m) n
      rw [← TreeZ.mkZ_eq_sub m n] at hn
      exact EdgeReach.trans hp hn

theorem side_reaches_spine_edges (axis : Child b) (z : TreeZ)
    (c : Child b) (hc : c ≠ axis) (w : Word (Child b)) :
    EdgeReach axis (Node.side z c hc w) (Node.spine z) := by
  induction w with
  | nil =>
      have hs : step axis (Node.spine z) c = Node.side z c hc [] := by
        simp only [step, dite_eq_right hc]
      have hf : EdgeReach axis (Node.spine z) (Node.side z c hc []) := by
        rw [← hs]
        exact EdgeReach.forward (Node.spine z) c
      exact EdgeReach.reverse hf
  | cons d w ih =>
      have hf : EdgeReach axis (Node.side z c hc w)
          (Node.side z c hc (d :: w)) :=
        EdgeReach.forward (Node.side z c hc w) d
      exact EdgeReach.trans (EdgeReach.reverse hf) ih

theorem node_reaches_spine (axis : Child b) (v : Node b axis) :
    ∃ z : TreeZ, EdgeReach axis v (Node.spine z) := by
  cases v with
  | spine z => exact ⟨z, EdgeReach.refl _⟩
  | side z c hc w =>
      exact ⟨z, side_reaches_spine_edges axis z c hc w⟩

theorem primitive_connected (axis : Child b) (u v : Node b axis) :
    EdgeReach axis u v := by
  obtain ⟨zu, hu⟩ := node_reaches_spine axis u
  obtain ⟨zv, hv⟩ := node_reaches_spine axis v
  have hu0 := origin_reaches_spine axis zu
  have hv0 := origin_reaches_spine axis zv
  exact EdgeReach.trans hu
    (EdgeReach.trans
      (EdgeReach.trans (EdgeReach.reverse hu0) hv0)
      (EdgeReach.reverse hv))

def InCone (axis : Child b) (root v : Node b axis) : Prop :=
  ∃ w : Word (Child b), descend axis root w = v

theorem descend_append_one (axis : Child b) (v : Node b axis)
    (w : Word (Child b)) (c : Child b) :
    descend axis v (w ++ [c]) = descend axis (step axis v c) w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      change step axis (descend axis v (w ++ [c])) d =
        step axis (descend axis (step axis v c) w) d
      rw [ih]

theorem primitive_step_irreflexive (axis : Child b) (v : Node b axis)
    (c : Child b) : step axis v c ≠ v := by
  intro h
  have hc : descend axis v [c] = v := h
  have he := no_forward_cycle axis v [c] hc
  cases he

theorem primitive_no_opposite_steps (axis : Child b) (v : Node b axis)
    (c d : Child b) : step axis (step axis v c) d ≠ v := by
  intro h
  have hc : descend axis v [d, c] = v := h
  have he := no_forward_cycle axis v [d, c] hc
  cases he

theorem not_inCone_child_parent (axis : Child b) (v : Node b axis)
    (c : Child b) : ¬ InCone axis (step axis v c) v := by
  intro h
  obtain ⟨w, hw⟩ := h
  have hc : descend axis v (w ++ [c]) = v := by
    rw [descend_append_one]
    exact hw
  have hn := no_forward_cycle axis v (w ++ [c]) hc
  cases w with
  | nil => cases hn
  | cons d w => cases hn

theorem inCone_step (axis : Child b) (root v : Node b axis)
    (c : Child b) (h : InCone axis root v) :
    InCone axis root (step axis v c) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨c :: w, ?_⟩
  change step axis (descend axis root w) c = step axis v c
  rw [hw]

theorem inCone_step_back_or_root (axis : Child b)
    (root v : Node b axis) (c : Child b)
    (h : InCone axis root (step axis v c)) :
    InCone axis root v ∨ step axis v c = root := by
  obtain ⟨w, hw⟩ := h
  cases w with
  | nil =>
      exact Or.inr hw.symm
  | cons d w =>
      left
      refine ⟨w, ?_⟩
      have hp := congrArg (parent axis) hw
      change parent axis (step axis (descend axis root w) d) =
        parent axis (step axis v c) at hp
      rw [parent_step, parent_step] at hp
      exact hp

inductive AvoidReach (axis : Child b) (cut : Node b axis) (cutDir : Child b) :
    Node b axis → Node b axis → Prop where
  | refl (v : Node b axis) : AvoidReach axis cut cutDir v v
  | forward (v : Node b axis) (c : Child b)
      (h : v ≠ cut ∨ c ≠ cutDir) :
      AvoidReach axis cut cutDir v (step axis v c)
  | reverse {u v : Node b axis} :
      AvoidReach axis cut cutDir u v → AvoidReach axis cut cutDir v u
  | trans {u v w : Node b axis} :
      AvoidReach axis cut cutDir u v →
      AvoidReach axis cut cutDir v w →
      AvoidReach axis cut cutDir u w

theorem inCone_avoid_iff (axis : Child b) (cut : Node b axis)
    (cutDir : Child b) {u v : Node b axis}
    (h : AvoidReach axis cut cutDir u v) :
    InCone axis (step axis cut cutDir) u ↔
      InCone axis (step axis cut cutDir) v := by
  induction h with
  | refl w =>
      exact Iff.rfl
  | forward w d hd =>
      constructor
      · intro hu
        exact inCone_step axis (step axis cut cutDir) w d hu
      · intro hv
        have hback := inCone_step_back_or_root axis
          (step axis cut cutDir) w d hv
        cases hback with
        | inl hw => exact hw
        | inr he =>
            have hp := child_edge_unique axis he
            cases hd with
            | inl hn => exact (hn hp.1).elim
            | inr hn => exact (hn hp.2).elim
  | reverse h ih =>
      exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ =>
      exact ih₁.trans ih₂

theorem primitive_edge_bridge (axis : Child b) (v : Node b axis)
    (c : Child b) :
    ¬ AvoidReach axis v c v (step axis v c) := by
  intro h
  have hi : InCone axis (step axis v c) (step axis v c) :=
    ⟨[], rfl⟩
  have ho : InCone axis (step axis v c) v :=
    (inCone_avoid_iff axis v c h).mpr hi
  exact not_inCone_child_parent axis v c ho

def PrimitiveCycle (axis : Child b) : Prop :=
  ∃ v : Node b axis, ∃ c : Child b,
    AvoidReach axis v c v (step axis v c)

theorem no_primitive_cycle (axis : Child b) :
    ¬ PrimitiveCycle axis := by
  intro h
  obtain ⟨v, c, hc⟩ := h
  exact primitive_edge_bridge axis v c hc

def inclNodeSucc (axis : Child b) :
    Node b axis → Node (TreeN.succ b) (Child.inclSucc axis)
  | .spine z => .spine z
  | .side z c hc w =>
      .side z (Child.inclSucc c)
        (fun h => hc (Child.incl_injective h))
        (ArityEmbedding.wordSucc w)

theorem inclNodeSucc_step (axis : Child b)
    (v : Node b axis) (c : Child b) :
    inclNodeSucc axis (step axis v c) =
      step (Child.inclSucc axis) (inclNodeSucc axis v) (Child.inclSucc c) := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · subst c
        change
          inclNodeSucc axis
            (if h : axis = axis then Node.spine (z + TreeZ.oneZ)
             else Node.side z axis h []) =
          (if h : Child.inclSucc axis = Child.inclSucc axis then
             Node.spine (z + TreeZ.oneZ)
           else Node.side z (Child.inclSucc axis) h [])
        rw [dite_eq_left (Eq.refl axis)]
        rw [dite_eq_left (Eq.refl (Child.inclSucc axis))]
        rfl
      · have hn : Child.inclSucc c ≠ Child.inclSucc axis := by
          intro he
          exact h (Child.incl_injective he)
        change
          inclNodeSucc axis
            (if h : c = axis then Node.spine (z + TreeZ.oneZ)
             else Node.side z c h []) =
          (if h : Child.inclSucc c = Child.inclSucc axis then
             Node.spine (z + TreeZ.oneZ)
           else Node.side z (Child.inclSucc c) h [])
        rw [dite_eq_right h]
        rw [dite_eq_right hn]
        rfl
  | side z d hd w =>
      rfl

theorem inclNodeSucc_parent (axis : Child b) (v : Node b axis) :
    inclNodeSucc axis (parent axis v) =
      parent (Child.inclSucc axis) (inclNodeSucc axis v) := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
      cases w with
      | nil => rfl
      | cons d w => rfl

theorem inclNodeSucc_incoming (axis : Child b) (v : Node b axis) :
    Child.inclSucc (incoming axis v) =
      incoming (Child.inclSucc axis) (inclNodeSucc axis v) := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
      cases w with
      | nil => rfl
      | cons d w => rfl

theorem inclNodeSucc_descend (axis : Child b)
    (v : Node b axis) (w : Word (Child b)) :
    inclNodeSucc axis (descend axis v w) =
      descend (Child.inclSucc axis) (inclNodeSucc axis v)
        (ArityEmbedding.wordSucc w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change inclNodeSucc axis (step axis (descend axis v w) c) =
        step (Child.inclSucc axis)
          (descend (Child.inclSucc axis) (inclNodeSucc axis v)
            (ArityEmbedding.wordSucc w)) (Child.inclSucc c)
      rw [inclNodeSucc_step, ih]

theorem inclNodeSucc_height (axis : Child b) (v : Node b axis) :
    height (Child.inclSucc axis) (inclNodeSucc axis v) = height axis v := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
      change z + TreeZ.ofN (TreeN.succ (Word.depth (ArityEmbedding.wordSucc w))) =
        z + TreeZ.ofN (TreeN.succ (Word.depth w))
      have hd : Word.depth (ArityEmbedding.wordSucc w) = Word.depth w :=
        ArityEmbedding.depth_mapWord ArityEmbedding.letterSucc w
      rw [hd]

theorem inclNodeSucc_injective (axis : Child b) :
    ∀ {u v : Node b axis},
      inclNodeSucc axis u = inclNodeSucc axis v → u = v := by
  intro u v h
  cases u with
  | spine z =>
      cases v with
      | spine t =>
          have hz : z = t := by
            have he := congrArg
              (fun x : Node (TreeN.succ b) (Child.inclSucc axis) =>
                match x with
                | .spine k => k
                | .side k _ _ _ => k) h
            exact he
          cases hz
          rfl
      | side t d hd w =>
          cases h
  | side z c hc w =>
      cases v with
      | spine t =>
          cases h
      | side t d hd w' =>
          have hz : z = t := by
            have he := congrArg
              (fun x : Node (TreeN.succ b) (Child.inclSucc axis) =>
                match x with
                | .spine k => k
                | .side k _ _ _ => k) h
            exact he
          have hc' : c = d := by
            have he := congrArg
              (fun x : Node (TreeN.succ b) (Child.inclSucc axis) =>
                match x with
                | .spine _ => Child.inclSucc axis
                | .side _ k _ _ => k) h
            exact Child.incl_injective he
          have hw : w = w' := by
            have he := congrArg
              (fun x : Node (TreeN.succ b) (Child.inclSucc axis) =>
                match x with
                | .spine _ => ([] : Word (Child (TreeN.succ b)))
                | .side _ _ _ s => s) h
            exact ArityEmbedding.wordSucc_injective he
          cases hz
          cases hc'
          cases hw
          rfl

theorem inclNodeSucc_reflect_step (axis : Child b)
    (u v : Node b axis) (c : Child b)
    (h : inclNodeSucc axis u =
      step (Child.inclSucc axis) (inclNodeSucc axis v) (Child.inclSucc c)) :
    u = step axis v c := by
  apply inclNodeSucc_injective axis
  rw [inclNodeSucc_step]
  exact h

theorem inclNodeSucc_inCone (axis : Child b)
    (root v : Node b axis) (h : InCone axis root v) :
    InCone (Child.inclSucc axis)
      (inclNodeSucc axis root) (inclNodeSucc axis v) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨ArityEmbedding.wordSucc w, ?_⟩
  rw [← inclNodeSucc_descend axis root w, hw]

theorem inclNodeSucc_reach (axis : Child b)
    {u v : Node b axis} (h : EdgeReach axis u v) :
    EdgeReach (Child.inclSucc axis)
      (inclNodeSucc axis u) (inclNodeSucc axis v) := by
  induction h with
  | refl v =>
      exact EdgeReach.refl _
  | forward v c =>
      rw [inclNodeSucc_step]
      exact EdgeReach.forward _ _
  | reverse h ih =>
      exact EdgeReach.reverse ih
  | trans h₁ h₂ ih₁ ih₂ =>
      exact EdgeReach.trans ih₁ ih₂

def inclNodeTwo (axis : Child b) :
    Node b axis →
      Node (TreeN.succ (TreeN.succ b))
        (Child.inclSucc (Child.inclSucc axis)) :=
  inclNodeSucc (Child.inclSucc axis) ∘ inclNodeSucc axis

theorem inclNodeTwo_step (axis : Child b) (v : Node b axis)
    (c : Child b) :
    inclNodeTwo axis (step axis v c) =
      step (Child.inclSucc (Child.inclSucc axis))
        (inclNodeTwo axis v) (Child.inclSucc (Child.inclSucc c)) := by
  change
    inclNodeSucc (Child.inclSucc axis) (inclNodeSucc axis (step axis v c)) =
      step (Child.inclSucc (Child.inclSucc axis))
        (inclNodeSucc (Child.inclSucc axis) (inclNodeSucc axis v))
        (Child.inclSucc (Child.inclSucc c))
  rw [inclNodeSucc_step, inclNodeSucc_step]

theorem inclNodeTwo_injective (axis : Child b) :
    ∀ {u v : Node b axis},
      inclNodeTwo axis u = inclNodeTwo axis v → u = v := by
  intro u v h
  apply inclNodeSucc_injective axis
  apply inclNodeSucc_injective (Child.inclSucc axis)
  exact h

theorem inclNodeTwo_height (axis : Child b) (v : Node b axis) :
    height (Child.inclSucc (Child.inclSucc axis)) (inclNodeTwo axis v) =
      height axis v := by
  change
    height (Child.inclSucc (Child.inclSucc axis))
      (inclNodeSucc (Child.inclSucc axis) (inclNodeSucc axis v)) =
        height axis v
  rw [inclNodeSucc_height, inclNodeSucc_height]

theorem inclNodeSucc_reflect_descend (axis : Child b)
    (root : Node b axis) :
    ∀ (w : Word (Child (TreeN.succ b))) (v : Node b axis),
      descend (Child.inclSucc axis) (inclNodeSucc axis root) w =
        inclNodeSucc axis v →
      ∃ t : Word (Child b),
        ArityEmbedding.wordSucc t = w ∧ descend axis root t = v := by
  intro w
  induction w with
  | nil =>
      intro v h
      refine ⟨[], rfl, ?_⟩
      change inclNodeSucc axis root = inclNodeSucc axis v at h
      exact inclNodeSucc_injective axis h
  | cons d w ih =>
      intro v h
      have hp :
          descend (Child.inclSucc axis) (inclNodeSucc axis root) w =
            inclNodeSucc axis (parent axis v) := by
        have he := congrArg (parent (Child.inclSucc axis)) h
        change
          parent (Child.inclSucc axis)
              (step (Child.inclSucc axis)
                (descend (Child.inclSucc axis) (inclNodeSucc axis root) w) d) =
            parent (Child.inclSucc axis) (inclNodeSucc axis v) at he
        rw [parent_step, ← inclNodeSucc_parent] at he
        exact he
      have hd : d = Child.inclSucc (incoming axis v) := by
        have he := congrArg (incoming (Child.inclSucc axis)) h
        change
          incoming (Child.inclSucc axis)
              (step (Child.inclSucc axis)
                (descend (Child.inclSucc axis) (inclNodeSucc axis root) w) d) =
            incoming (Child.inclSucc axis) (inclNodeSucc axis v) at he
        rw [incoming_step, ← inclNodeSucc_incoming] at he
        exact he
      obtain ⟨t, ht, hv⟩ := ih (parent axis v) hp
      refine ⟨incoming axis v :: t, ?_, ?_⟩
      · change Child.inclSucc (incoming axis v) ::
          ArityEmbedding.wordSucc t = d :: w
        rw [hd, ht]
      · change step axis (descend axis root t) (incoming axis v) = v
        rw [hv, step_parent]

theorem inclNodeSucc_reflect_cone (axis : Child b)
    (root v : Node b axis)
    (h : InCone (Child.inclSucc axis)
      (inclNodeSucc axis root) (inclNodeSucc axis v)) :
    InCone axis root v := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨t, _, ht⟩ := inclNodeSucc_reflect_descend axis root w v hw
  exact ⟨t, ht⟩

theorem inclNodeSucc_cone_iff (axis : Child b)
    (root v : Node b axis) :
    InCone axis root v ↔
      InCone (Child.inclSucc axis)
        (inclNodeSucc axis root) (inclNodeSucc axis v) := by
  constructor
  · exact inclNodeSucc_inCone axis root v
  · exact inclNodeSucc_reflect_cone axis root v

theorem inclNodeSucc_reflect_unlabelled_step (axis : Child b)
    (u v : Node b axis) (d : Child (TreeN.succ b))
    (h : step (Child.inclSucc axis) (inclNodeSucc axis u) d =
      inclNodeSucc axis v) :
    ∃ c : Child b,
      d = Child.inclSucc c ∧ step axis u c = v := by
  have hp : u = parent axis v := by
    apply inclNodeSucc_injective axis
    have he := congrArg (parent (Child.inclSucc axis)) h
    rw [parent_step, ← inclNodeSucc_parent] at he
    exact he
  have hc : d = Child.inclSucc (incoming axis v) := by
    have he := congrArg (incoming (Child.inclSucc axis)) h
    rw [incoming_step, ← inclNodeSucc_incoming] at he
    exact he
  refine ⟨incoming axis v, hc, ?_⟩
  rw [hp]
  exact step_parent axis v

theorem inclNodeSucc_new_child_absent (axis : Child b)
    (v : Node b axis) :
    ¬ ∃ u : Node b axis,
      inclNodeSucc axis u =
        step (Child.inclSucc axis) (inclNodeSucc axis v)
          (Child.last UnitChild.only b) := by
  intro h
  obtain ⟨u, hu⟩ := h
  have hc : Child.inclSucc (incoming axis u) =
      Child.last UnitChild.only b := by
    have hleft : Child.inclSucc (incoming axis u) =
        incoming (Child.inclSucc axis) (inclNodeSucc axis u) :=
      inclNodeSucc_incoming axis u
    have he := congrArg (incoming (Child.inclSucc axis)) hu
    have hright : incoming (Child.inclSucc axis)
        (step (Child.inclSucc axis) (inclNodeSucc axis v)
          (Child.last UnitChild.only b)) = Child.last UnitChild.only b :=
      incoming_step (Child.inclSucc axis) (inclNodeSucc axis v)
        (Child.last UnitChild.only b)
    exact hleft.trans (he.trans hright)
  exact Child.last_ne_incl UnitChild.only (incoming axis u) hc.symm


inductive OmegaNode (axis : TreeN) : Type where
  | spine (z : TreeZ) : OmegaNode axis
  | side (z : TreeZ) (c : TreeN) (off : c ≠ axis)
      (w : Word TreeN) : OmegaNode axis

def omegaStep (axis : TreeN) : OmegaNode axis → TreeN → OmegaNode axis
  | .spine z, c =>
      if h : c = axis then .spine (z + TreeZ.oneZ) else .side z c h []
  | .side z d hd w, c => .side z d hd (c :: w)

def omegaParent (axis : TreeN) : OmegaNode axis → OmegaNode axis
  | .spine z => .spine (z + -TreeZ.oneZ)
  | .side z _ _ [] => .spine z
  | .side z d hd (_ :: w) => .side z d hd w

def omegaIncoming (axis : TreeN) : OmegaNode axis → TreeN
  | .spine _ => axis
  | .side _ d _ [] => d
  | .side _ _ _ (c :: _) => c

def omegaDescend (axis : TreeN) (v : OmegaNode axis) :
    Word TreeN → OmegaNode axis
  | [] => v
  | c :: w => omegaStep axis (omegaDescend axis v w) c

def omegaHeight (axis : TreeN) : OmegaNode axis → TreeZ
  | .spine z => z
  | .side z _ _ w => z + TreeZ.ofN (TreeN.succ (Word.depth w))

def omegaNode (axis : Child b) : Node b axis → OmegaNode axis.idx
  | .spine z => .spine z
  | .side z c hc w =>
      .side z c.idx (fun h => hc (Child.ext h)) (ArityEmbedding.wordOmega w)

theorem omegaNode_step (axis : Child b) (v : Node b axis) (c : Child b) :
    omegaNode axis (step axis v c) =
      omegaStep axis.idx (omegaNode axis v) c.idx := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · subst c
        change
          omegaNode axis
            (if h : axis = axis then Node.spine (z + TreeZ.oneZ)
             else Node.side z axis h []) =
          (if h : axis.idx = axis.idx then OmegaNode.spine (z + TreeZ.oneZ)
           else OmegaNode.side z axis.idx h [])
        rw [dite_eq_left (Eq.refl axis)]
        rw [dite_eq_left (Eq.refl axis.idx)]
        rfl
      · have hn : c.idx ≠ axis.idx := by
          intro he
          exact h (Child.ext he)
        change
          omegaNode axis
            (if h : c = axis then Node.spine (z + TreeZ.oneZ)
             else Node.side z c h []) =
          (if h : c.idx = axis.idx then OmegaNode.spine (z + TreeZ.oneZ)
           else OmegaNode.side z c.idx h [])
        rw [dite_eq_right h]
        rw [dite_eq_right hn]
        rfl
  | side z d hd w => rfl

theorem omegaNode_parent (axis : Child b) (v : Node b axis) :
    omegaNode axis (parent axis v) =
      omegaParent axis.idx (omegaNode axis v) := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
      cases w with
      | nil => rfl
      | cons d w => rfl

theorem omegaNode_incoming (axis : Child b) (v : Node b axis) :
    (incoming axis v).idx = omegaIncoming axis.idx (omegaNode axis v) := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
      cases w with
      | nil => rfl
      | cons d w => rfl

theorem omegaNode_descend (axis : Child b)
    (v : Node b axis) (w : Word (Child b)) :
    omegaNode axis (descend axis v w) =
      omegaDescend axis.idx (omegaNode axis v) (ArityEmbedding.wordOmega w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change omegaNode axis (step axis (descend axis v w) c) =
        omegaStep axis.idx
          (omegaDescend axis.idx (omegaNode axis v) (ArityEmbedding.wordOmega w)) c.idx
      rw [omegaNode_step, ih]

theorem omegaNode_height (axis : Child b) (v : Node b axis) :
    omegaHeight axis.idx (omegaNode axis v) = height axis v := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
      change z + TreeZ.ofN (TreeN.succ (Word.depth (ArityEmbedding.wordOmega w))) =
        z + TreeZ.ofN (TreeN.succ (Word.depth w))
      have hd : Word.depth (ArityEmbedding.wordOmega w) = Word.depth w :=
        ArityEmbedding.depth_mapWord ArityEmbedding.letterOmega w
      rw [hd]

theorem omegaNode_injective (axis : Child b) :
    ∀ {u v : Node b axis}, omegaNode axis u = omegaNode axis v → u = v := by
  intro u v h
  cases u with
  | spine z =>
      cases v with
      | spine t =>
          have hz : z = t := by
            have he := congrArg
              (fun x : OmegaNode axis.idx =>
                match x with
                | .spine k => k
                | .side k _ _ _ => k) h
            exact he
          cases hz
          rfl
      | side t d hd w => cases h
  | side z c hc w =>
      cases v with
      | spine t => cases h
      | side t d hd w' =>
          have hz : z = t := by
            have he := congrArg
              (fun x : OmegaNode axis.idx =>
                match x with
                | .spine k => k
                | .side k _ _ _ => k) h
            exact he
          have hc' : c = d := by
            have he := congrArg
              (fun x : OmegaNode axis.idx =>
                match x with
                | .spine _ => axis.idx
                | .side _ k _ _ => k) h
            exact Child.ext he
          have hw : w = w' := by
            have he := congrArg
              (fun x : OmegaNode axis.idx =>
                match x with
                | .spine _ => ([] : Word TreeN)
                | .side _ _ _ s => s) h
            exact ArityEmbedding.wordOmega_injective he
          cases hz
          cases hc'
          cases hw
          rfl

theorem omegaNode_succ_coherent (axis : Child b) (v : Node b axis) :
    omegaNode (Child.inclSucc axis) (inclNodeSucc axis v) = omegaNode axis v := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
      change
        OmegaNode.side z c.idx
          (fun h => hc (Child.ext h))
          (ArityEmbedding.wordOmega (ArityEmbedding.wordSucc w)) =
        OmegaNode.side z c.idx
          (fun h => hc (Child.ext h))
          (ArityEmbedding.wordOmega w)
      rw [ArityEmbedding.wordOmega_wordSucc]

theorem omegaParent_step (axis : TreeN) (v : OmegaNode axis) (c : TreeN) :
    omegaParent axis (omegaStep axis v c) = v := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · simp only [omegaStep, dite_eq_left h, omegaParent, right_cancel_one]
      · simp only [omegaStep, dite_eq_right h, omegaParent]
  | side z d hd w => rfl

theorem omegaIncoming_step (axis : TreeN) (v : OmegaNode axis) (c : TreeN) :
    omegaIncoming axis (omegaStep axis v c) = c := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · subst c
        change omegaIncoming axis
          (if h : axis = axis then OmegaNode.spine (z + TreeZ.oneZ)
           else OmegaNode.side z axis h []) = axis
        rw [dite_eq_left (Eq.refl axis)]
        rfl
      · simp only [omegaStep, dite_eq_right h, omegaIncoming]
  | side z d hd w => rfl

theorem omegaStep_parent (axis : TreeN) (v : OmegaNode axis) :
    omegaStep axis (omegaParent axis v) (omegaIncoming axis v) = v := by
  cases v with
  | spine z =>
      change
        (if h : axis = axis then OmegaNode.spine ((z + -TreeZ.oneZ) + TreeZ.oneZ)
         else OmegaNode.side (z + -TreeZ.oneZ) axis h []) = OmegaNode.spine z
      rw [dite_eq_left (Eq.refl axis), left_cancel_one]
  | side z c hc w =>
      cases w with
      | nil => simp only [omegaParent, omegaIncoming, omegaStep, dite_eq_right hc]
      | cons d w => rfl

def zeroAxis {b : TreeN} (hb : TreeN.PathLT TreeN.zero b) : Child b :=
  ⟨TreeN.zero, hb⟩

theorem omega_spine_common {b : TreeN} (hb : TreeN.PathLT TreeN.zero b) (z : TreeZ) :
    omegaNode (zeroAxis hb) (Node.spine z) = OmegaNode.spine z := rfl

theorem omega_vertex_union (v : OmegaNode TreeN.zero) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ u : Node b (zeroAxis hb), omegaNode (zeroAxis hb) u = v := by
  cases v with
  | spine z =>
      exact ⟨TreeN.succ TreeN.zero, TreeN.lt_succ_self TreeN.zero,
        Node.spine z, rfl⟩
  | side z c hc w =>
      let b : TreeN := ArityEmbedding.bound (TreeN.zero :: c :: w)
      have ha : TreeN.PathLT TreeN.zero b :=
        ArityEmbedding.lt_bound (Or.inl rfl)
      have hd : TreeN.PathLT c b :=
        ArityEmbedding.lt_bound (Or.inr (Or.inl rfl))
      have hw : ∀ n, ListOps.InL n w → TreeN.PathLT n b := by
        intro n hn
        exact ArityEmbedding.lt_bound (Or.inr (Or.inr hn))
      let d : Child b := ⟨c, hd⟩
      have hne : d ≠ zeroAxis ha := by
        intro he
        exact hc (congrArg Child.idx he)
      refine ⟨b, ha, Node.side z d hne (ArityEmbedding.liftWord b w hw), ?_⟩
      change
        OmegaNode.side z c (fun h => hne (Child.ext h))
          (ArityEmbedding.wordOmega (ArityEmbedding.liftWord b w hw)) =
        OmegaNode.side z c hc w
      rw [ArityEmbedding.wordOmega_liftWord]
      rfl

theorem omega_edge_union (v : OmegaNode TreeN.zero) (c : TreeN) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ u : Node b (zeroAxis hb), ∃ d : Child b,
        omegaNode (zeroAxis hb) u = v ∧ d.idx = c ∧
        omegaNode (zeroAxis hb) (step (zeroAxis hb) u d) =
          omegaStep TreeN.zero v c := by
  obtain ⟨b, hb, w, hw⟩ := omega_vertex_union (omegaStep TreeN.zero v c)
  refine ⟨b, hb, parent (zeroAxis hb) w, incoming (zeroAxis hb) w, ?_, ?_, ?_⟩
  · have hp : omegaNode (zeroAxis hb) (parent (zeroAxis hb) w) =
        omegaParent TreeN.zero (omegaNode (zeroAxis hb) w) :=
      omegaNode_parent (zeroAxis hb) w
    have ht : omegaParent TreeN.zero (omegaNode (zeroAxis hb) w) =
        omegaParent TreeN.zero (omegaStep TreeN.zero v c) :=
      congrArg (omegaParent TreeN.zero) hw
    exact hp.trans (ht.trans (omegaParent_step TreeN.zero v c))
  · calc
      (incoming (zeroAxis hb) w).idx =
          omegaIncoming TreeN.zero (omegaNode (zeroAxis hb) w) :=
            omegaNode_incoming (zeroAxis hb) w
      _ = omegaIncoming TreeN.zero (omegaStep TreeN.zero v c) := by rw [hw]
      _ = c := omegaIncoming_step TreeN.zero v c
  · rw [step_parent, hw]


def FiniteTransverse (axis : Child b) : Type :=
  {c : Child b // c ≠ axis}

def OmegaTransverse (axis : TreeN) : Type :=
  {c : TreeN // c ≠ axis}

def transverseOmega (axis : Child b) :
    FiniteTransverse axis → OmegaTransverse axis.idx
  | ⟨c, hc⟩ => ⟨c.idx, fun h => hc (Child.ext h)⟩

def transverseSucc (axis : Child b) :
    FiniteTransverse axis → FiniteTransverse (Child.inclSucc axis)
  | ⟨c, hc⟩ =>
      ⟨Child.inclSucc c, fun h => hc (Child.incl_injective h)⟩

theorem transverseOmega_injective (axis : Child b) :
    ∀ {c d : FiniteTransverse axis},
      transverseOmega axis c = transverseOmega axis d → c = d := by
  intro c d h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  exact Child.ext he

theorem transverseOmega_succ_coherent (axis : Child b)
    (c : FiniteTransverse axis) :
    transverseOmega (Child.inclSucc axis) (transverseSucc axis c) =
      transverseOmega axis c := by
  cases c with
  | mk c hc => rfl

theorem transverseOmega_union (c : OmegaTransverse TreeN.zero) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ d : FiniteTransverse (zeroAxis hb),
        (transverseOmega (zeroAxis hb) d).val = c.val := by
  cases c with
  | mk c hc =>
      let b : TreeN := TreeN.succ c
      have hb : TreeN.PathLT TreeN.zero b := TreeN.zero_lt_succ c
      have hd : TreeN.PathLT c b := TreeN.lt_succ_self c
      let d : Child b := ⟨c, hd⟩
      have hne : d ≠ zeroAxis hb := by
        intro he
        exact hc (congrArg Child.idx he)
      exact ⟨b, hb, ⟨d, hne⟩, rfl⟩

theorem omega_new_direction_not_finite (axis : Child b) (z : TreeZ) :
    ∀ v : Node b axis,
      omegaNode axis v ≠ omegaStep axis.idx (OmegaNode.spine z) b := by
  intro v hv
  have he := congrArg (omegaIncoming axis.idx) hv
  have hi : (incoming axis v).idx = b := by
    calc
      (incoming axis v).idx = omegaIncoming axis.idx (omegaNode axis v) :=
        omegaNode_incoming axis v
      _ = omegaIncoming axis.idx (omegaStep axis.idx (OmegaNode.spine z) b) := he
      _ = b := omegaIncoming_step axis.idx (OmegaNode.spine z) b
  have hh : TreeN.PathLT (incoming axis v).idx b := (incoming axis v).lt
  rw [hi] at hh
  exact TreeN.lt_irrefl b hh

inductive OmegaReach (axis : TreeN) : OmegaNode axis → OmegaNode axis → Prop where
  | refl (v : OmegaNode axis) : OmegaReach axis v v
  | forward (v : OmegaNode axis) (c : TreeN) :
      OmegaReach axis v (omegaStep axis v c)
  | reverse {u v : OmegaNode axis} :
      OmegaReach axis u v → OmegaReach axis v u
  | trans {u v w : OmegaNode axis} :
      OmegaReach axis u v → OmegaReach axis v w → OmegaReach axis u w

theorem omegaNode_reach (axis : Child b)
    {u v : Node b axis} (h : EdgeReach axis u v) :
    OmegaReach axis.idx (omegaNode axis u) (omegaNode axis v) := by
  induction h with
  | refl v =>
      exact OmegaReach.refl _
  | forward v c =>
      rw [omegaNode_step]
      exact OmegaReach.forward _ _
  | reverse h ih =>
      exact OmegaReach.reverse ih
  | trans h₁ h₂ ih₁ ih₂ =>
      exact OmegaReach.trans ih₁ ih₂

theorem omega_reaches_origin (v : OmegaNode TreeN.zero) :
    OmegaReach TreeN.zero v (OmegaNode.spine TreeZ.zeroZ) := by
  obtain ⟨b, hb, u, hu⟩ := omega_vertex_union v
  have hc := primitive_connected (zeroAxis hb) u (Node.spine TreeZ.zeroZ)
  have hr := omegaNode_reach (zeroAxis hb) hc
  change OmegaReach TreeN.zero (omegaNode (zeroAxis hb) u)
    (OmegaNode.spine TreeZ.zeroZ) at hr
  rw [hu] at hr
  exact hr

theorem omega_primitive_connected (u v : OmegaNode TreeN.zero) :
    OmegaReach TreeN.zero u v := by
  have hu := omega_reaches_origin u
  have hv := omega_reaches_origin v
  exact OmegaReach.trans hu (OmegaReach.reverse hv)

theorem omega_child_edge_unique (axis : TreeN)
    {v w : OmegaNode axis} {c d : TreeN}
    (h : omegaStep axis v c = omegaStep axis w d) : v = w ∧ c = d := by
  constructor
  · have hp := congrArg (omegaParent axis) h
    simpa only [omegaParent_step] using hp
  · have hc := congrArg (omegaIncoming axis) h
    simpa only [omegaIncoming_step] using hc

theorem omegaHeight_step (axis : TreeN) (v : OmegaNode axis) (c : TreeN) :
    omegaHeight axis (omegaStep axis v c) = omegaHeight axis v + TreeZ.oneZ := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · subst c
        change omegaHeight axis
          (if h : axis = axis then OmegaNode.spine (z + TreeZ.oneZ)
           else OmegaNode.side z axis h []) = z + TreeZ.oneZ
        rw [dite_eq_left (Eq.refl axis)]
        rfl
      · change omegaHeight axis
          (if h : c = axis then OmegaNode.spine (z + TreeZ.oneZ)
           else OmegaNode.side z c h []) = z + TreeZ.oneZ
        rw [dite_eq_right h]
        rfl
  | side z d hd w =>
      change z + TreeZ.ofN (TreeN.succ (TreeN.succ (Word.depth w))) =
        (z + TreeZ.ofN (TreeN.succ (Word.depth w))) + TreeZ.oneZ
      rw [ofN_succ]
      exact (TreeZ.add_assoc' z
        (TreeZ.ofN (TreeN.succ (Word.depth w))) TreeZ.oneZ).symm

theorem omegaHeight_descend (axis : TreeN) (v : OmegaNode axis)
    (w : Word TreeN) :
    omegaHeight axis (omegaDescend axis v w) =
      omegaHeight axis v + TreeZ.ofN (Word.depth w) := by
  induction w with
  | nil =>
      change omegaHeight axis v = omegaHeight axis v + TreeZ.ofN TreeN.zero
      rw [TreeZ.ofN_zero, CSR.add_zero]
  | cons c w ih =>
      change omegaHeight axis (omegaStep axis (omegaDescend axis v w) c) =
        omegaHeight axis v + TreeZ.ofN (TreeN.succ (Word.depth w))
      rw [omegaHeight_step, ih, ofN_succ, TreeZ.add_assoc']

theorem omega_no_forward_cycle (axis : TreeN) (v : OmegaNode axis)
    (w : Word TreeN) (h : omegaDescend axis v w = v) : w = [] := by
  have hh : omegaHeight axis v + TreeZ.ofN (Word.depth w) = omegaHeight axis v := by
    have he := congrArg (omegaHeight axis) h
    rw [omegaHeight_descend] at he
    exact he
  have hz : TreeZ.ofN (Word.depth w) = (𝟘 : TreeZ) := by
    apply CRing.add_left_cancel (a := omegaHeight axis v)
    rw [CSR.add_zero]
    exact hh
  have hd : Word.depth w = TreeN.zero :=
    TreeZ.ofN_injective (hz.trans (TreeZ.ofN_zero).symm)
  cases w with
  | nil => rfl
  | cons c w =>
      exact (TreeN.succ_ne_zero (Word.depth w) hd).elim

theorem omega_descend_append_one (axis : TreeN) (v : OmegaNode axis)
    (w : Word TreeN) (c : TreeN) :
    omegaDescend axis v (w ++ [c]) = omegaDescend axis (omegaStep axis v c) w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      change omegaStep axis (omegaDescend axis v (w ++ [c])) d =
        omegaStep axis (omegaDescend axis (omegaStep axis v c) w) d
      rw [ih]

def OmegaInCone (axis : TreeN) (root v : OmegaNode axis) : Prop :=
  ∃ w : Word TreeN, omegaDescend axis root w = v

theorem omega_not_inCone_child_parent (axis : TreeN) (v : OmegaNode axis)
    (c : TreeN) : ¬ OmegaInCone axis (omegaStep axis v c) v := by
  intro h
  obtain ⟨w, hw⟩ := h
  have hc : omegaDescend axis v (w ++ [c]) = v := by
    rw [omega_descend_append_one]
    exact hw
  have hn := omega_no_forward_cycle axis v (w ++ [c]) hc
  cases w with
  | nil => cases hn
  | cons d w => cases hn

theorem omega_inCone_step (axis : TreeN) (root v : OmegaNode axis)
    (c : TreeN) (h : OmegaInCone axis root v) :
    OmegaInCone axis root (omegaStep axis v c) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨c :: w, ?_⟩
  change omegaStep axis (omegaDescend axis root w) c = omegaStep axis v c
  rw [hw]

theorem omega_inCone_step_back_or_root (axis : TreeN)
    (root v : OmegaNode axis) (c : TreeN)
    (h : OmegaInCone axis root (omegaStep axis v c)) :
    OmegaInCone axis root v ∨ omegaStep axis v c = root := by
  obtain ⟨w, hw⟩ := h
  cases w with
  | nil =>
      exact Or.inr hw.symm
  | cons d w =>
      left
      refine ⟨w, ?_⟩
      have hp := congrArg (omegaParent axis) hw
      change omegaParent axis (omegaStep axis (omegaDescend axis root w) d) =
        omegaParent axis (omegaStep axis v c) at hp
      rw [omegaParent_step, omegaParent_step] at hp
      exact hp

inductive OmegaAvoidReach (axis : TreeN) (cut : OmegaNode axis) (cutDir : TreeN) :
    OmegaNode axis → OmegaNode axis → Prop where
  | refl (v : OmegaNode axis) : OmegaAvoidReach axis cut cutDir v v
  | forward (v : OmegaNode axis) (c : TreeN)
      (h : v ≠ cut ∨ c ≠ cutDir) :
      OmegaAvoidReach axis cut cutDir v (omegaStep axis v c)
  | reverse {u v : OmegaNode axis} :
      OmegaAvoidReach axis cut cutDir u v → OmegaAvoidReach axis cut cutDir v u
  | trans {u v w : OmegaNode axis} :
      OmegaAvoidReach axis cut cutDir u v →
      OmegaAvoidReach axis cut cutDir v w →
      OmegaAvoidReach axis cut cutDir u w

theorem omega_inCone_avoid_iff (axis : TreeN) (cut : OmegaNode axis)
    (cutDir : TreeN) {u v : OmegaNode axis}
    (h : OmegaAvoidReach axis cut cutDir u v) :
    OmegaInCone axis (omegaStep axis cut cutDir) u ↔
      OmegaInCone axis (omegaStep axis cut cutDir) v := by
  induction h with
  | refl w =>
      exact Iff.rfl
  | forward w d hd =>
      constructor
      · intro hu
        exact omega_inCone_step axis (omegaStep axis cut cutDir) w d hu
      · intro hv
        have hback := omega_inCone_step_back_or_root axis
          (omegaStep axis cut cutDir) w d hv
        cases hback with
        | inl hw => exact hw
        | inr he =>
            have hp := omega_child_edge_unique axis he
            cases hd with
            | inl hn => exact (hn hp.1).elim
            | inr hn => exact (hn hp.2).elim
  | reverse h ih =>
      exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ =>
      exact ih₁.trans ih₂

theorem omega_primitive_edge_bridge (axis : TreeN) (v : OmegaNode axis)
    (c : TreeN) :
    ¬ OmegaAvoidReach axis v c v (omegaStep axis v c) := by
  intro h
  have hi : OmegaInCone axis (omegaStep axis v c) (omegaStep axis v c) :=
    ⟨[], rfl⟩
  have ho : OmegaInCone axis (omegaStep axis v c) v :=
    (omega_inCone_avoid_iff axis v c h).mpr hi
  exact omega_not_inCone_child_parent axis v c ho

def OmegaPrimitiveCycle (axis : TreeN) : Prop :=
  ∃ v : OmegaNode axis, ∃ c : TreeN,
    OmegaAvoidReach axis v c v (omegaStep axis v c)

theorem omega_no_primitive_cycle (axis : TreeN) :
    ¬ OmegaPrimitiveCycle axis := by
  intro h
  obtain ⟨v, c, hc⟩ := h
  exact omega_primitive_edge_bridge axis v c hc


def omegaSymbols : OmegaNode TreeN.zero → List TreeN
  | .spine _ => []
  | .side _ c _ w => c :: w

def omegaFamilySymbols : List (OmegaNode TreeN.zero) → List TreeN
  | [] => [TreeN.zero]
  | v :: vs => ListOps.appL (omegaSymbols v) (omegaFamilySymbols vs)

theorem omegaFamilySymbols_zero (vs : List (OmegaNode TreeN.zero)) :
    ListOps.InL TreeN.zero (omegaFamilySymbols vs) := by
  induction vs with
  | nil => exact Or.inl rfl
  | cons v vs ih =>
      exact ListOps.inL_appL_right (omegaSymbols v) ih

theorem omegaFamilySymbols_member :
    (vs : List (OmegaNode TreeN.zero)) →
    (v : OmegaNode TreeN.zero) →
    ListOps.InL v vs →
    (n : TreeN) →
    ListOps.InL n (omegaSymbols v) →
    ListOps.InL n (omegaFamilySymbols vs)
  | [], _, hv, _, _ => hv.elim
  | u :: us, v, hv, n, hn => by
      cases hv with
      | inl he =>
          cases he
          exact ListOps.inL_appL_left (omegaFamilySymbols us) hn
      | inr ht =>
          exact ListOps.inL_appL_right (omegaSymbols u)
            (omegaFamilySymbols_member us v ht n hn)

def omegaLiftAt (b : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    (v : OmegaNode TreeN.zero) →
    (∀ n : TreeN, ListOps.InL n (omegaSymbols v) → TreeN.PathLT n b) →
    Node b (zeroAxis hb)
  | .spine z, _ => .spine z
  | .side z c hc w, h =>
      .side z ⟨c, h c (Or.inl rfl)⟩
        (by
          intro he
          exact hc (congrArg Child.idx he))
        (ArityEmbedding.liftWord b w (fun n hn => h n (Or.inr hn)))

theorem omegaLiftAt_spec (b : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    (v : OmegaNode TreeN.zero) →
    (h : ∀ n : TreeN, ListOps.InL n (omegaSymbols v) → TreeN.PathLT n b) →
    omegaNode (zeroAxis hb) (omegaLiftAt b hb v h) = v
  | .spine z, _ => rfl
  | .side z c hc w, h => by
      change OmegaNode.side z c hc
        (ArityEmbedding.wordOmega
          (ArityEmbedding.liftWord b w (fun n hn => h n (Or.inr hn)))) =
        OmegaNode.side z c hc w
      rw [ArityEmbedding.wordOmega_liftWord]

theorem omega_finite_data_stage
    (vs : List (OmegaNode TreeN.zero)) (cs : List TreeN) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      (∀ v : OmegaNode TreeN.zero, ListOps.InL v vs →
        ∃ u : Node b (zeroAxis hb), omegaNode (zeroAxis hb) u = v) ∧
      (∀ c : TreeN, ListOps.InL c cs →
        ∃ d : Child b, d.idx = c) := by
  let codes := ListOps.appL (omegaFamilySymbols vs) cs
  let b := ArityEmbedding.bound codes
  have hb : TreeN.PathLT TreeN.zero b :=
    ArityEmbedding.lt_bound
      (ListOps.inL_appL_left cs (omegaFamilySymbols_zero vs))
  refine ⟨b, hb, ?_, ?_⟩
  · intro v hv
    have hcodes : ∀ n : TreeN,
        ListOps.InL n (omegaSymbols v) → TreeN.PathLT n b := by
      intro n hn
      apply ArityEmbedding.lt_bound
      exact ListOps.inL_appL_left cs
        (omegaFamilySymbols_member vs v hv n hn)
    exact ⟨omegaLiftAt b hb v hcodes, omegaLiftAt_spec b hb v hcodes⟩
  · intro c hc
    have hl : ListOps.InL c codes :=
      ListOps.inL_appL_right (omegaFamilySymbols vs) hc
    exact ⟨⟨c, ArityEmbedding.lt_bound hl⟩, rfl⟩

theorem omega_finite_subgraph_stage
    (vs : List (OmegaNode TreeN.zero))
    (edges : List (OmegaNode TreeN.zero × TreeN)) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      (∀ v : OmegaNode TreeN.zero, ListOps.InL v vs →
        ∃ u : Node b (zeroAxis hb), omegaNode (zeroAxis hb) u = v) ∧
      (∀ e : OmegaNode TreeN.zero × TreeN, ListOps.InL e edges →
        ∃ u : Node b (zeroAxis hb), ∃ d : Child b,
          omegaNode (zeroAxis hb) u = e.1 ∧ d.idx = e.2 ∧
          omegaNode (zeroAxis hb) (step (zeroAxis hb) u d) =
            omegaStep TreeN.zero e.1 e.2) := by
  obtain ⟨b, hb, hv, hd⟩ :=
    omega_finite_data_stage
      (ListOps.appL vs (ListOps.mapL Prod.fst edges))
      (ListOps.mapL Prod.snd edges)
  refine ⟨b, hb, ?_, ?_⟩
  · intro v hm
    exact hv v (ListOps.inL_appL_left _ hm)
  · intro e he
    obtain ⟨u, hu⟩ := hv e.1
      (ListOps.inL_appL_right vs (ListOps.inL_mapL Prod.fst he))
    obtain ⟨d, hc⟩ := hd e.2 (ListOps.inL_mapL Prod.snd he)
    refine ⟨u, d, hu, hc, ?_⟩
    rw [omegaNode_step, hu, hc]
    rfl


def omegaBase : OmegaNode TreeN.zero → TreeZ
  | .spine z => z
  | .side z _ _ _ => z

theorem omega_side_from_spine (z : TreeZ) (c : TreeN)
    (hc : c ≠ TreeN.zero) (w : Word TreeN) :
    omegaDescend TreeN.zero (OmegaNode.spine z) (w ++ [c]) =
      OmegaNode.side z c hc w := by
  induction w with
  | nil =>
      change (if h : c = TreeN.zero then
          OmegaNode.spine (z + TreeZ.oneZ)
        else OmegaNode.side z c h []) = OmegaNode.side z c hc []
      rw [dite_eq_right hc]
  | cons d w ih =>
      change omegaStep TreeN.zero
          (omegaDescend TreeN.zero (OmegaNode.spine z) (w ++ [c])) d =
        OmegaNode.side z c hc (d :: w)
      rw [ih]
      rfl

theorem omega_descend_comp (axis : TreeN) (v : OmegaNode axis)
    (w t : Word TreeN) :
    omegaDescend axis (omegaDescend axis v w) t =
      omegaDescend axis v (t ++ w) := by
  induction t with
  | nil => rfl
  | cons c t ih =>
      change omegaStep axis (omegaDescend axis (omegaDescend axis v w) t) c =
        omegaStep axis (omegaDescend axis v (t ++ w)) c
      rw [ih]

theorem omega_spine_repeat (z : TreeZ) (n : TreeN) :
    omegaDescend TreeN.zero (OmegaNode.spine z) (Word.rep TreeN.zero n) =
      OmegaNode.spine (z + TreeZ.ofN n) := by
  induction n with
  | nil =>
      change OmegaNode.spine z = OmegaNode.spine (z + TreeZ.ofN TreeN.zero)
      rw [TreeZ.ofN_zero, CSR.add_zero]
  | cons c n ih =>
      cases c
      change omegaStep TreeN.zero
          (omegaDescend TreeN.zero (OmegaNode.spine z) (Word.rep TreeN.zero n))
          TreeN.zero =
        OmegaNode.spine (z + TreeZ.ofN (TreeN.succ n))
      rw [ih]
      change (if h : TreeN.zero = TreeN.zero then
          OmegaNode.spine ((z + TreeZ.ofN n) + TreeZ.oneZ)
        else OmegaNode.side (z + TreeZ.ofN n) TreeN.zero h []) =
          OmegaNode.spine (z + TreeZ.ofN (TreeN.succ n))
      rw [dite_eq_left (Eq.refl TreeN.zero), ofN_succ, TreeZ.add_assoc']

private theorem omega_add_sub_cancel (x y : TreeZ) :
    x + (y + -x) = y := by
  calc
    x + (y + -x) = x + (-x + y) := by rw [TreeZ.add_comm' y (-x)]
    _ = (x + -x) + y := (TreeZ.add_assoc' x (-x) y).symm
    _ = (-x + x) + y := by rw [TreeZ.add_comm' x (-x)]
    _ = TreeZ.zeroZ + y := by rw [TreeZ.neg_add_cancel']
    _ = y := TreeZ.zero_add' y

theorem omega_spine_below (x y : TreeZ) (h : TreeZ.LE x y) :
    ∃ w : Word TreeN,
      omegaDescend TreeN.zero (OmegaNode.spine x) w = OmegaNode.spine y := by
  let n : TreeN := (y + -x).pos
  have hn : y + -x = TreeZ.ofN n := TreeZ.nonNeg_eq h
  refine ⟨Word.rep TreeN.zero n, ?_⟩
  rw [omega_spine_repeat]
  calc
    OmegaNode.spine (x + TreeZ.ofN n) =
        OmegaNode.spine (x + (y + -x)) := by rw [hn]
    _ = OmegaNode.spine y := by rw [omega_add_sub_cancel]

theorem omega_from_lower_spine (x : TreeZ) (v : OmegaNode TreeN.zero)
    (h : TreeZ.LE x (omegaBase v)) :
    OmegaInCone TreeN.zero (OmegaNode.spine x) v := by
  cases v with
  | spine z =>
      obtain ⟨w, hw⟩ := omega_spine_below x z h
      exact ⟨w, hw⟩
  | side z c hc w =>
      obtain ⟨t, ht⟩ := omega_spine_below x z h
      refine ⟨(w ++ [c]) ++ t, ?_⟩
      calc
        omegaDescend TreeN.zero (OmegaNode.spine x) ((w ++ [c]) ++ t) =
            omegaDescend TreeN.zero
              (omegaDescend TreeN.zero (OmegaNode.spine x) t) (w ++ [c]) :=
                (omega_descend_comp TreeN.zero (OmegaNode.spine x) t (w ++ [c])).symm
        _ = omegaDescend TreeN.zero (OmegaNode.spine z) (w ++ [c]) := by rw [ht]
        _ = OmegaNode.side z c hc w := omega_side_from_spine z c hc w

def omegaMinZ (x y : TreeZ) : TreeZ :=
  if _h : TreeZ.LE x y then x else y

theorem omegaMinZ_le_left (x y : TreeZ) : TreeZ.LE (omegaMinZ x y) x := by
  by_cases h : TreeZ.LE x y
  · simp only [omegaMinZ, dite_eq_left h]
    exact TreeZ.le_refl x
  · simp only [omegaMinZ, dite_eq_right h]
    cases TreeZ.le_total x y with
    | inl hxy => exact (h hxy).elim
    | inr hyx => exact hyx

theorem omegaMinZ_le_right (x y : TreeZ) : TreeZ.LE (omegaMinZ x y) y := by
  by_cases h : TreeZ.LE x y
  · simp only [omegaMinZ, dite_eq_left h]
    exact h
  · simp only [omegaMinZ, dite_eq_right h]
    exact TreeZ.le_refl y

def omegaListMinBase : List (OmegaNode TreeN.zero) → TreeZ
  | [] => TreeZ.zeroZ
  | v :: vs => omegaMinZ (omegaBase v) (omegaListMinBase vs)

theorem omegaListMinBase_le (vs : List (OmegaNode TreeN.zero))
    (v : OmegaNode TreeN.zero) (hv : ListOps.InL v vs) :
    TreeZ.LE (omegaListMinBase vs) (omegaBase v) := by
  induction vs with
  | nil => exact hv.elim
  | cons u us ih =>
      cases hv with
      | inl he =>
          cases he
          exact omegaMinZ_le_left (omegaBase v) (omegaListMinBase us)
      | inr ht =>
          exact TreeZ.le_trans
            (omegaMinZ_le_right (omegaBase u) (omegaListMinBase us))
            (ih ht)

theorem omega_finite_common_ancestor (vs : List (OmegaNode TreeN.zero)) :
    ∃ z : TreeZ, ∀ v : OmegaNode TreeN.zero,
      ListOps.InL v vs →
        OmegaInCone TreeN.zero (OmegaNode.spine z) v := by
  refine ⟨omegaListMinBase vs, ?_⟩
  intro v hv
  exact omega_from_lower_spine (omegaListMinBase vs) v
    (omegaListMinBase_le vs v hv)

def omegaSubgraphVertices
    (vs : List (OmegaNode TreeN.zero))
    (edges : List (OmegaNode TreeN.zero × TreeN)) :
    List (OmegaNode TreeN.zero) :=
  ListOps.appL vs
    (ListOps.appL (ListOps.mapL Prod.fst edges)
      (ListOps.mapL (fun e => omegaStep TreeN.zero e.1 e.2) edges))

theorem omega_subgraph_common_ancestor
    (vs : List (OmegaNode TreeN.zero))
    (edges : List (OmegaNode TreeN.zero × TreeN)) :
    ∃ z : TreeZ,
      (∀ v : OmegaNode TreeN.zero, ListOps.InL v vs →
        OmegaInCone TreeN.zero (OmegaNode.spine z) v) ∧
      (∀ e : OmegaNode TreeN.zero × TreeN, ListOps.InL e edges →
        OmegaInCone TreeN.zero (OmegaNode.spine z) e.1 ∧
        OmegaInCone TreeN.zero (OmegaNode.spine z)
          (omegaStep TreeN.zero e.1 e.2)) := by
  obtain ⟨z, hz⟩ := omega_finite_common_ancestor
    (omegaSubgraphVertices vs edges)
  refine ⟨z, ?_, ?_⟩
  · intro v hv
    exact hz v (ListOps.inL_appL_left _ hv)
  · intro e he
    constructor
    · exact hz e.1
        (ListOps.inL_appL_right vs
          (ListOps.inL_appL_left _ (ListOps.inL_mapL Prod.fst he)))
    · exact hz (omegaStep TreeN.zero e.1 e.2)
        (ListOps.inL_appL_right vs
          (ListOps.inL_appL_right (ListOps.mapL Prod.fst edges)
            (ListOps.inL_mapL (fun e => omegaStep TreeN.zero e.1 e.2) he)))

theorem omega_finite_anchored_stage
    (vs : List (OmegaNode TreeN.zero))
    (edges : List (OmegaNode TreeN.zero × TreeN)) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b, ∃ z : TreeZ,
      (∀ v : OmegaNode TreeN.zero, ListOps.InL v vs →
        ∃ u : Node b (zeroAxis hb),
          omegaNode (zeroAxis hb) u = v ∧
          OmegaInCone TreeN.zero (OmegaNode.spine z) v) ∧
      (∀ e : OmegaNode TreeN.zero × TreeN, ListOps.InL e edges →
        ∃ u : Node b (zeroAxis hb), ∃ d : Child b,
          omegaNode (zeroAxis hb) u = e.1 ∧ d.idx = e.2 ∧
          omegaNode (zeroAxis hb) (step (zeroAxis hb) u d) =
            omegaStep TreeN.zero e.1 e.2 ∧
          OmegaInCone TreeN.zero (OmegaNode.spine z) e.1 ∧
          OmegaInCone TreeN.zero (OmegaNode.spine z)
            (omegaStep TreeN.zero e.1 e.2)) := by
  obtain ⟨b, hb, hv, he⟩ := omega_finite_subgraph_stage vs edges
  obtain ⟨z, ha, hc⟩ := omega_subgraph_common_ancestor vs edges
  refine ⟨b, hb, z, ?_, ?_⟩
  · intro v hm
    obtain ⟨u, hu⟩ := hv v hm
    exact ⟨u, hu, ha v hm⟩
  · intro e hm
    obtain ⟨u, d, hu, hd, hed⟩ := he e hm
    have hac := hc e hm
    exact ⟨u, d, hu, hd, hed, hac.1, hac.2⟩



end Rootless
end LocalStar
