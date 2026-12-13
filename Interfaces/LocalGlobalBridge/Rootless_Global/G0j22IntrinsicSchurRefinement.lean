import Rootless_Global.G0j21IntrinsicTerminalElimination

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

def omegaNestedTerminalWords
    (vs : List (OmegaNode TreeN.zero))
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) :
    List (Word (Child b)) :=
  filterL (fun w => memB (omegaChartVertex C w) vs) C.terminals.list

theorem omegaNestedTerminalWords_mem_iff
    (vs : List (OmegaNode TreeN.zero))
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (w : Word (Child b)) :
    InL w (omegaNestedTerminalWords vs C) ↔
      InL w C.terminals.list ∧ InL (omegaChartVertex C w) vs := by
  unfold omegaNestedTerminalWords
  rw [inL_filterL_iff]
  constructor
  · intro h
    exact ⟨h.1, (memB_iff (omegaChartVertex C w) vs).mp h.2⟩
  · intro h
    exact ⟨h.1, (memB_iff (omegaChartVertex C w) vs).mpr h.2⟩

def omegaNestedChart
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v) :
    OmegaFiniteResponseChart b (zeroAxis hb) where
  origin := C.origin
  terminals := {
    list := omegaNestedTerminalWords vs C
    nodup := nodup_filterL _ C.terminals.nodup
    nonempty := by
      obtain ⟨v, hv⟩ := hne
      obtain ⟨w, hw, he⟩ := (hcover v).mp (hsubset v hv)
      refine ⟨w, (omegaNestedTerminalWords_mem_iff vs C w).mpr ?_⟩
      constructor
      · exact hw
      · rw [he]
        exact hv
  }

theorem omegaNestedChart_vertex
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (w : Word (Child b)) :
    omegaChartVertex (omegaNestedChart vs ws hne hsubset C hcover) w =
      omegaChartVertex C w := rfl

theorem omegaNestedChart_terminal_iff
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (w : Word (Child b)) :
    InL w (omegaNestedChart vs ws hne hsubset C hcover).terminals.list ↔
      InL w C.terminals.list ∧ InL (omegaChartVertex C w) vs :=
  omegaNestedTerminalWords_mem_iff vs C w

theorem omegaNestedChart_cover
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v) :
    ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔
        ∃ w, InL w (omegaNestedChart vs ws hne hsubset C hcover).terminals.list ∧
          omegaChartVertex (omegaNestedChart vs ws hne hsubset C hcover) w = v := by
  intro v
  constructor
  · intro hv
    obtain ⟨w, hw, he⟩ := (hcover v).mp (hsubset v hv)
    refine ⟨w, ?_, ?_⟩
    · exact (omegaNestedChart_terminal_iff vs ws hne hsubset C hcover w).mpr
        ⟨hw, by rw [he]; exact hv⟩
    · exact (omegaNestedChart_vertex vs ws hne hsubset C hcover w).trans he
  · intro h
    obtain ⟨w, hw, he⟩ := h
    have hv := ((omegaNestedChart_terminal_iff vs ws hne hsubset C hcover w).mp hw).2
    rw [omegaNestedChart_vertex vs ws hne hsubset C hcover w] at he
    rw [he] at hv
    exact hv

theorem omegaNestedChart_incl
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v) :
    FTree.TermIncl (omegaNestedChart vs ws hne hsubset C hcover).terminals
      C.terminals := by
  intro w hw
  exact ((omegaNestedChart_terminal_iff vs ws hne hsubset C hcover w).mp hw).1

theorem omegaNestedChart_schur
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (x y : Word (Child b)) :
    FTree.schurSeq (omegaChartResponse C)
      (omegaRefSchedule C.terminals
        (omegaNestedChart vs ws hne hsubset C hcover).terminals) x y =
    omegaChartResponse (omegaNestedChart vs ws hne hsubset C hcover) x y := by
  change FTree.schurSeq (FTree.freeResp C.terminals)
      (omegaRefSchedule C.terminals
        (omegaNestedChart vs ws hne hsubset C hcover).terminals) x y =
      FTree.freeResp (omegaNestedChart vs ws hne hsubset C hcover).terminals x y
  exact omegaRefSchedule_freeResp C.terminals
    (omegaNestedChart vs ws hne hsubset C hcover).terminals
    (omegaNestedChart_incl vs ws hne hsubset C hcover) x y

theorem omegaFiniteDtNEntry_schur_any_chart
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C D : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcoverD : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w D.terminals.list ∧ omegaChartVertex D w = v)
    (hincl : FTree.TermIncl D.terminals C.terminals)
    (horigin : D.origin = C.origin)
    (l : List (Word (Child b)))
    (hl : FTree.RefSchedule C.terminals D.terminals l)
    (u v : Word (Child b))
    (hu : InL u D.terminals.list)
    (A : QStar)
    (hA : OmegaFiniteDtNEntry vs (omegaChartVertex C u)
      (omegaChartVertex C v) A) :
    A = FTree.schurSeq (omegaChartResponse C) l u v := by
  have hVertex : ∀ w : Word (Child b),
      omegaChartVertex D w = omegaChartVertex C w := by
    intro w
    unfold omegaChartVertex
    rw [horigin]
  have hA' : OmegaFiniteDtNEntry vs
      (omegaChartVertex D u) (omegaChartVertex D v) A := by
    rw [hVertex u, hVertex v]
    exact hA
  calc
    A = omegaChartResponse D u v :=
      omegaFiniteDtNEntry_chart vs hne D hcoverD u v hu A hA'
    _ = FTree.schurSeq (omegaChartResponse C) l u v :=
      (FTree.freeResp_refine hincl hl u v).symm

theorem omegaFiniteDtNEntry_nested_schur_chart
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (x y : Word (Child b))
    (hx : InL x C.terminals.list)
    (hxS : InL (omegaChartVertex C x) vs)
    (A : QStar)
    (hA : OmegaFiniteDtNEntry vs (omegaChartVertex C x)
      (omegaChartVertex C y) A) :
    A = FTree.schurSeq (omegaChartResponse C)
      (omegaRefSchedule C.terminals
        (omegaNestedChart vs ws hne hsubset C hcover).terminals) x y := by
  let D := omegaNestedChart vs ws hne hsubset C hcover
  have hxD : InL x D.terminals.list :=
    (omegaNestedChart_terminal_iff vs ws hne hsubset C hcover x).mpr
      ⟨hx, hxS⟩
  have hA' : OmegaFiniteDtNEntry vs
      (omegaChartVertex D x) (omegaChartVertex D y) A := by
    change OmegaFiniteDtNEntry vs
      (omegaChartVertex C x) (omegaChartVertex C y) A
    exact hA
  calc
    A = omegaChartResponse D x y :=
      omegaFiniteDtNEntry_chart vs hne D
        (omegaNestedChart_cover vs ws hne hsubset C hcover) x y hxD A hA'
    _ = FTree.schurSeq (omegaChartResponse C)
        (omegaRefSchedule C.terminals D.terminals) x y :=
      (omegaNestedChart_schur vs ws hne hsubset C hcover x y).symm

theorem omegaFiniteDtNEntry_nested_schur_exists
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (x y : OmegaNode TreeN.zero)
    (hx : InL x vs) (hy : InL y vs)
    (A : QStar) (hA : OmegaFiniteDtNEntry vs x y A) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ C D : OmegaFiniteResponseChart b (zeroAxis hb),
        ∃ u v : Word (Child b), ∃ l : List (Word (Child b)),
          (∀ z : OmegaNode TreeN.zero,
            InL z ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = z) ∧
          (∀ z : OmegaNode TreeN.zero,
            InL z vs ↔ ∃ w, InL w D.terminals.list ∧ omegaChartVertex D w = z) ∧
          FTree.TermIncl D.terminals C.terminals ∧
          FTree.RefSchedule C.terminals D.terminals l ∧
          omegaChartVertex C u = x ∧
          omegaChartVertex C v = y ∧
          A = FTree.schurSeq (omegaChartResponse C) l u v := by
  obtain ⟨b, hb, C, hcover⟩ :=
    omegaFiniteTerminals_chart_exists ws ⟨x, hsubset x hx⟩
  obtain ⟨u, hu, heU⟩ := (hcover x).mp (hsubset x hx)
  obtain ⟨v, hv, heV⟩ := (hcover y).mp (hsubset y hy)
  let D := omegaNestedChart vs ws hne hsubset C hcover
  let l := omegaRefSchedule C.terminals D.terminals
  have hUS : InL (omegaChartVertex C u) vs := by
    rw [heU]
    exact hx
  have hA' : OmegaFiniteDtNEntry vs
      (omegaChartVertex C u) (omegaChartVertex C v) A := by
    rw [heU, heV]
    exact hA
  have hSchur := omegaFiniteDtNEntry_nested_schur_chart vs ws hne
    hsubset C hcover u v hu hUS A hA'
  exact ⟨b, hb, C, D, u, v, l,
    hcover,
    omegaNestedChart_cover vs ws hne hsubset C hcover,
    omegaNestedChart_incl vs ws hne hsubset C hcover,
    omegaRefSchedule_valid C.terminals D.terminals,
    heU, heV, hSchur⟩

end Rootless
end LocalStar
