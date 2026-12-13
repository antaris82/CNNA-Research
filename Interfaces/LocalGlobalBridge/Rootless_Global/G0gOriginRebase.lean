import Rootless_Global.G0fFixedFrameOverlap

namespace LocalStar
namespace Rootless

variable {b : TreeN} {axis : Child b}

theorem descend_rebase_comp (axis : Child b) (v : Node b axis)
    (p w : Word (Child b)) :
    descend axis v (w ++ p) = descend axis (descend axis v p) w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change step axis (descend axis v (w ++ p)) c =
        step axis (descend axis (descend axis v p) w) c
      rw [ih]

theorem descend_spine_rep (axis : Child b) (z : TreeZ) (n : TreeN) :
    descend axis (Node.spine z) (Word.rep axis n) =
      Node.spine (z + TreeZ.ofN n) := by
  induction n with
  | nil =>
      change Node.spine z = Node.spine (z + TreeZ.ofN TreeN.zero)
      rw [TreeZ.ofN_zero, CSR.add_zero]
  | cons c n ih =>
      cases c
      change step axis
          (descend axis (Node.spine z) (Word.rep axis n)) axis =
        Node.spine (z + TreeZ.ofN (TreeN.succ n))
      rw [ih]
      have hs : TreeZ.ofN (TreeN.succ n) =
          TreeZ.ofN n + TreeZ.oneZ := by
        calc
          TreeZ.ofN (TreeN.succ n) = TreeZ.ofN (TreeN.one + n) := rfl
          _ = TreeZ.ofN TreeN.one + TreeZ.ofN n :=
            TreeZ.ofN_add TreeN.one n
          _ = TreeZ.ofN n + TreeZ.oneZ := by
            rw [TreeZ.add_comm' (TreeZ.ofN TreeN.one) (TreeZ.ofN n)]
            rfl
      change (if h : axis = axis then
          Node.spine ((z + TreeZ.ofN n) + TreeZ.oneZ)
        else Node.side (z + TreeZ.ofN n) axis h []) =
        Node.spine (z + TreeZ.ofN (TreeN.succ n))
      rw [dite_eq_left (Eq.refl axis), hs,
        TreeZ.add_assoc' z (TreeZ.ofN n) TreeZ.oneZ]

def omegaChartRaiseOrigin (C : OmegaFiniteResponseChart b axis) (n : TreeN) :
    OmegaFiniteResponseChart b axis where
  origin := C.origin + TreeZ.ofN n
  terminals := C.terminals

theorem omegaChartRaiseOrigin_vertex (C : OmegaFiniteResponseChart b axis)
    (n : TreeN) (w : Word (Child b)) :
    omegaChartVertex C (w ++ Word.rep axis n) =
      omegaChartVertex (omegaChartRaiseOrigin C n) w := by
  change omegaNode axis
      (descend axis (Node.spine C.origin) (w ++ Word.rep axis n)) =
    omegaNode axis
      (descend axis (Node.spine (C.origin + TreeZ.ofN n)) w)
  rw [descend_rebase_comp axis (Node.spine C.origin)
    (Word.rep axis n) w, descend_spine_rep]

theorem omegaChartOrigin_offset (x y : TreeZ) (h : TreeZ.LE x y) :
    x + TreeZ.ofN ((y + -x).pos) = y := by
  have hn : y + -x = TreeZ.ofN ((y + -x).pos) :=
    TreeZ.nonNeg_eq h
  rw [← hn]
  calc
    x + (y + -x) = x + (-x + y) := by
      rw [TreeZ.add_comm' y (-x)]
    _ = (x + -x) + y :=
      (TreeZ.add_assoc' x (-x) y).symm
    _ = (-x + x) + y := by
      rw [TreeZ.add_comm' x (-x)]
    _ = TreeZ.zeroZ + y := by
      rw [TreeZ.neg_add_cancel']
    _ = y := TreeZ.zero_add' y

theorem omegaChartOrigin_comparable
    (C D : OmegaFiniteResponseChart b axis) :
    (∃ n : TreeN, C.origin + TreeZ.ofN n = D.origin) ∨
      (∃ n : TreeN, D.origin + TreeZ.ofN n = C.origin) := by
  cases TreeZ.le_total C.origin D.origin with
  | inl h =>
      exact Or.inl ⟨(D.origin + -C.origin).pos,
        omegaChartOrigin_offset C.origin D.origin h⟩
  | inr h =>
      exact Or.inr ⟨(C.origin + -D.origin).pos,
        omegaChartOrigin_offset D.origin C.origin h⟩

theorem omegaChartVertex_rebase_iff
    (C D : OmegaFiniteResponseChart b axis) (n : TreeN)
    (hOrigin : C.origin + TreeZ.ofN n = D.origin)
    (x y : Word (Child b)) :
    omegaChartVertex C x = omegaChartVertex D y ↔
      x = y ++ Word.rep axis n := by
  have hr : (omegaChartRaiseOrigin C n).origin = D.origin := hOrigin
  have hv : omegaChartVertex (omegaChartRaiseOrigin C n) y =
      omegaChartVertex D y :=
    omegaChartVertex_origin_eq (omegaChartRaiseOrigin C n) D hr y
  constructor
  · intro h
    apply omegaChartVertex_injective C
    calc
      omegaChartVertex C x = omegaChartVertex D y := h
      _ = omegaChartVertex (omegaChartRaiseOrigin C n) y := hv.symm
      _ = omegaChartVertex C (y ++ Word.rep axis n) :=
        (omegaChartRaiseOrigin_vertex C n y).symm
  · intro h
    cases h
    exact (omegaChartRaiseOrigin_vertex C n y).trans hv

theorem omegaChartVertex_comparable
    (C D : OmegaFiniteResponseChart b axis)
    (x y : Word (Child b)) :
    (∃ n : TreeN,
      C.origin + TreeZ.ofN n = D.origin ∧
      (omegaChartVertex C x = omegaChartVertex D y ↔
        x = y ++ Word.rep axis n)) ∨
    (∃ n : TreeN,
      D.origin + TreeZ.ofN n = C.origin ∧
      (omegaChartVertex C x = omegaChartVertex D y ↔
        y = x ++ Word.rep axis n)) := by
  cases omegaChartOrigin_comparable C D with
  | inl h =>
      obtain ⟨n, hn⟩ := h
      exact Or.inl ⟨n, hn, omegaChartVertex_rebase_iff C D n hn x y⟩
  | inr h =>
      obtain ⟨n, hn⟩ := h
      have hv := omegaChartVertex_rebase_iff D C n hn y x
      refine Or.inr ⟨n, hn, ?_⟩
      constructor
      · intro he
        exact hv.mp he.symm
      · intro he
        exact (hv.mpr he).symm

theorem omegaChartSupport_rebase_iff
    (C D : OmegaFiniteResponseChart b axis) (n : TreeN)
    (hOrigin : C.origin + TreeZ.ofN n = D.origin)
    (hSupport : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v ↔ omegaChartTerminalAt D v)
    (w : Word (Child b)) :
    ListOps.InL w D.terminals.list ↔
      ListOps.InL (w ++ Word.rep axis n) C.terminals.list := by
  constructor
  · intro hw
    have hs : omegaChartTerminalAt C (omegaChartVertex D w) :=
      (hSupport _).mpr ⟨w, hw, rfl⟩
    obtain ⟨x, hx, he⟩ := hs
    have hcoord : x = w ++ Word.rep axis n :=
      (omegaChartVertex_rebase_iff C D n hOrigin x w).mp he
    exact hcoord ▸ hx
  · intro hw
    have hs : omegaChartTerminalAt D
        (omegaChartVertex C (w ++ Word.rep axis n)) :=
      (hSupport _).mp ⟨w ++ Word.rep axis n, hw, rfl⟩
    obtain ⟨x, hx, he⟩ := hs
    have hv : omegaChartVertex C (w ++ Word.rep axis n) =
        omegaChartVertex D w :=
      (omegaChartVertex_rebase_iff C D n hOrigin _ w).mpr rfl
    have hcoord : x = w :=
      omegaChartVertex_injective D (he.trans hv)
    exact hcoord ▸ hx

theorem omegaChartSupport_comparable
    (C D : OmegaFiniteResponseChart b axis)
    (hSupport : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v ↔ omegaChartTerminalAt D v) :
    (∃ n : TreeN,
      C.origin + TreeZ.ofN n = D.origin ∧
      ∀ w : Word (Child b),
        ListOps.InL w D.terminals.list ↔
          ListOps.InL (w ++ Word.rep axis n) C.terminals.list) ∨
    (∃ n : TreeN,
      D.origin + TreeZ.ofN n = C.origin ∧
      ∀ w : Word (Child b),
        ListOps.InL w C.terminals.list ↔
          ListOps.InL (w ++ Word.rep axis n) D.terminals.list) := by
  cases omegaChartOrigin_comparable C D with
  | inl h =>
      obtain ⟨n, hn⟩ := h
      exact Or.inl ⟨n, hn, omegaChartSupport_rebase_iff C D n hn hSupport⟩
  | inr h =>
      obtain ⟨n, hn⟩ := h
      have hs : ∀ v : OmegaNode axis.idx,
          omegaChartTerminalAt D v ↔ omegaChartTerminalAt C v :=
        fun v => (hSupport v).symm
      exact Or.inr ⟨n, hn, omegaChartSupport_rebase_iff D C n hn hs⟩

end Rootless
end LocalStar
