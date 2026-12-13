import Rootless_Global.G0h2bSuffixDtNTransport

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

def omegaRefSchedule (B C : Ground.Terminals b) : List (Word (Child b)) :=
  filterL (fun x => ! C.memB x) B.list

theorem omegaRefSchedule_valid (B C : Ground.Terminals b) :
    FTree.RefSchedule B C (omegaRefSchedule B C) := by
  constructor
  · exact nodup_filterL (fun x => ! C.memB x) B.nodup
  · intro x
    change InL x (filterL (fun u => ! C.memB u) B.list) ↔
      (InL x B.list ∧ ¬ InL x C.list)
    rw [inL_filterL_iff]
    constructor
    · intro ⟨hB, hn⟩
      refine ⟨hB, ?_⟩
      cases h : C.memB x with
      | true =>
          rw [h] at hn
          exact nomatch hn
      | false =>
          exact (memB_false_iff x C.list).mp h
    · intro ⟨hB, hC⟩
      refine ⟨hB, ?_⟩
      have hFalse : C.memB x = false := memB_false hC
      rw [hFalse]
      rfl

theorem omegaRefSchedule_freeResp (B C : Ground.Terminals b)
    (hCB : FTree.TermIncl C B) (x y : Word (Child b)) :
    FTree.schurSeq (FTree.freeResp B) (omegaRefSchedule B C) x y =
      FTree.freeResp C x y :=
  FTree.freeResp_refine hCB (omegaRefSchedule_valid B C) x y

theorem omegaRefSchedule_chain
    (B C D : Ground.Terminals b)
    (hDC : FTree.TermIncl D C) (hCB : FTree.TermIncl C B)
    (x y : Word (Child b)) :
    FTree.schurSeq
      (FTree.schurSeq (FTree.freeResp B) (omegaRefSchedule B C))
      (omegaRefSchedule C D) x y = FTree.freeResp D x y := by
  calc
    FTree.schurSeq
        (FTree.schurSeq (FTree.freeResp B) (omegaRefSchedule B C))
        (omegaRefSchedule C D) x y =
      FTree.schurSeq (FTree.freeResp C) (omegaRefSchedule C D) x y :=
        FTree.schurSeq_congr (omegaRefSchedule C D)
          (fun u v => omegaRefSchedule_freeResp B C hCB u v) x y
    _ = FTree.freeResp D x y := omegaRefSchedule_freeResp C D hDC x y

theorem omegaRefSchedule_chain_coherent
    (B C D : Ground.Terminals b)
    (hDC : FTree.TermIncl D C) (hCB : FTree.TermIncl C B)
    (x y : Word (Child b)) :
    FTree.schurSeq
      (FTree.schurSeq (FTree.freeResp B) (omegaRefSchedule B C))
      (omegaRefSchedule C D) x y =
    FTree.schurSeq (FTree.freeResp B) (omegaRefSchedule B D) x y := by
  calc
    FTree.schurSeq
        (FTree.schurSeq (FTree.freeResp B) (omegaRefSchedule B C))
        (omegaRefSchedule C D) x y =
      FTree.freeResp D x y := omegaRefSchedule_chain B C D hDC hCB x y
    _ = FTree.schurSeq (FTree.freeResp B) (omegaRefSchedule B D) x y :=
      (omegaRefSchedule_freeResp B D
        (fun u hu => hCB u (hDC u hu)) x y).symm

theorem omegaSuffix_termIncl (B C : Ground.Terminals b)
    (hCB : FTree.TermIncl C B) (p : Word (Child b)) :
    FTree.TermIncl (omegaSuffixTerminals C p) (omegaSuffixTerminals B p) := by
  intro x hx
  obtain ⟨w, hw, he⟩ := (omegaSuffixTerminals_mem_iff C p x).mp hx
  exact (omegaSuffixTerminals_mem_iff B p x).mpr ⟨w, hCB w hw, he⟩

theorem omegaSuffix_refSchedule (B C : Ground.Terminals b)
    (p : Word (Child b)) {l : List (Word (Child b))}
    (hl : FTree.RefSchedule B C l) :
    FTree.RefSchedule (omegaSuffixTerminals B p) (omegaSuffixTerminals C p)
      (mapL (omegaSuffix p) l) := by
  constructor
  · exact nodup_mapL_inj (omegaSuffix p)
      (fun _ _ h => omegaSuffix_injective p h) l hl.1
  · intro x
    constructor
    · intro hx
      obtain ⟨w, hw, he⟩ := inL_mapL_inv hx
      obtain ⟨hwB, hwC⟩ := (hl.2 w).mp hw
      refine ⟨?_, ?_⟩
      · rw [he]
        exact inL_mapL (omegaSuffix p) hwB
      · intro hxC
        obtain ⟨z, hz, hez⟩ := inL_mapL_inv hxC
        have hwz : w = z := omegaSuffix_injective p (he.symm.trans hez)
        exact hwC (hwz.symm ▸ hz)
    · intro ⟨hxB, hxC⟩
      obtain ⟨w, hw, he⟩ := inL_mapL_inv hxB
      have hn : ¬ InL w C.list := by
        intro hwC
        apply hxC
        rw [he]
        exact inL_mapL (omegaSuffix p) hwC
      rw [he]
      exact inL_mapL (omegaSuffix p) ((hl.2 w).mpr ⟨hw, hn⟩)

theorem omegaSuffix_refinement_commutes
    (B C : Ground.Terminals b) (hCB : FTree.TermIncl C B)
    (p x y : Word (Child b)) :
    FTree.schurSeq (FTree.freeResp (omegaSuffixTerminals B p))
      (mapL (omegaSuffix p) (omegaRefSchedule B C))
      (omegaSuffix p x) (omegaSuffix p y) = FTree.freeResp C x y := by
  calc
    FTree.schurSeq (FTree.freeResp (omegaSuffixTerminals B p))
        (mapL (omegaSuffix p) (omegaRefSchedule B C))
        (omegaSuffix p x) (omegaSuffix p y) =
      FTree.freeResp (omegaSuffixTerminals C p) (omegaSuffix p x) (omegaSuffix p y) :=
        FTree.freeResp_refine (omegaSuffix_termIncl B C hCB p)
          (omegaSuffix_refSchedule B C p (omegaRefSchedule_valid B C))
          (omegaSuffix p x) (omegaSuffix p y)
    _ = FTree.freeResp C x y := freeResp_suffix C p x y

variable {axis : Child b}

theorem omegaChartSupport_incl_same_origin
    (C D : OmegaFiniteResponseChart b axis)
    (hOrigin : C.origin = D.origin)
    (hIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v → omegaChartTerminalAt D v) :
    FTree.TermIncl C.terminals D.terminals := by
  intro x hx
  obtain ⟨w, hw, he⟩ := hIncl (omegaChartVertex C x) ⟨x, hx, rfl⟩
  have hcoord : x = w := omegaChartVertex_injective C (by
    calc
      omegaChartVertex C x = omegaChartVertex D w := he.symm
      _ = omegaChartVertex C w :=
        (omegaChartVertex_origin_eq C D hOrigin w).symm)
  exact hcoord.symm ▸ hw

theorem omegaChartResponse_refine_same_origin
    (C D : OmegaFiniteResponseChart b axis)
    (hOrigin : C.origin = D.origin)
    (hIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v → omegaChartTerminalAt D v)
    (x y : Word (Child b)) :
    FTree.schurSeq (omegaChartResponse D)
      (omegaRefSchedule D.terminals C.terminals) x y =
        omegaChartResponse C x y :=
  omegaRefSchedule_freeResp D.terminals C.terminals
    (omegaChartSupport_incl_same_origin C D hOrigin hIncl) x y

theorem omegaChartResponse_overlap_same_origin
    (C D E : OmegaFiniteResponseChart b axis)
    (hEC : E.origin = C.origin) (hED : E.origin = D.origin)
    (hECIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt E v → omegaChartTerminalAt C v)
    (hEDIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt E v → omegaChartTerminalAt D v)
    (x y : Word (Child b)) :
    FTree.schurSeq (omegaChartResponse C)
      (omegaRefSchedule C.terminals E.terminals) x y =
    FTree.schurSeq (omegaChartResponse D)
      (omegaRefSchedule D.terminals E.terminals) x y := by
  calc
    FTree.schurSeq (omegaChartResponse C)
        (omegaRefSchedule C.terminals E.terminals) x y =
      omegaChartResponse E x y :=
        omegaChartResponse_refine_same_origin E C hEC hECIncl x y
    _ = FTree.schurSeq (omegaChartResponse D)
          (omegaRefSchedule D.terminals E.terminals) x y :=
        (omegaChartResponse_refine_same_origin E D hED hEDIncl x y).symm

theorem omegaChartSupport_incl_earlier
    (C D : OmegaFiniteResponseChart b axis) (n : TreeN)
    (hOrigin : C.origin + TreeZ.ofN n = D.origin)
    (hIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v → omegaChartTerminalAt D v) :
    FTree.TermIncl C.terminals
      (omegaSuffixTerminals D.terminals (Word.rep axis n)) := by
  intro x hx
  obtain ⟨w, hw, he⟩ := hIncl (omegaChartVertex C x) ⟨x, hx, rfl⟩
  have hcoord : x = w ++ Word.rep axis n :=
    (omegaChartVertex_rebase_iff C D n hOrigin x w).mp he.symm
  exact (omegaSuffixTerminals_mem_iff D.terminals (Word.rep axis n) x).mpr
    ⟨w, hw, hcoord.trans (omegaSuffix_eq_append (Word.rep axis n) w).symm⟩

theorem omegaChartResponse_refine_earlier
    (C D : OmegaFiniteResponseChart b axis) (n : TreeN)
    (hOrigin : C.origin + TreeZ.ofN n = D.origin)
    (hIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v → omegaChartTerminalAt D v)
    (x y : Word (Child b)) :
    FTree.schurSeq
      (FTree.freeResp (omegaSuffixTerminals D.terminals (Word.rep axis n)))
      (omegaRefSchedule (omegaSuffixTerminals D.terminals (Word.rep axis n))
        C.terminals) x y = omegaChartResponse C x y :=
  omegaRefSchedule_freeResp
    (omegaSuffixTerminals D.terminals (Word.rep axis n)) C.terminals
    (omegaChartSupport_incl_earlier C D n hOrigin hIncl) x y

theorem omegaChartSupport_incl_later
    (C D : OmegaFiniteResponseChart b axis) (n : TreeN)
    (hOrigin : D.origin + TreeZ.ofN n = C.origin)
    (hIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v → omegaChartTerminalAt D v) :
    FTree.TermIncl (omegaSuffixTerminals C.terminals (Word.rep axis n))
      D.terminals := by
  intro x hx
  obtain ⟨w, hw, he⟩ :=
    (omegaSuffixTerminals_mem_iff C.terminals (Word.rep axis n) x).mp hx
  obtain ⟨z, hz, hvertex⟩ :=
    hIncl (omegaChartVertex C w) ⟨w, hw, rfl⟩
  have hzw : z = w ++ Word.rep axis n :=
    (omegaChartVertex_rebase_iff D C n hOrigin z w).mp hvertex
  have hxw : x = w ++ Word.rep axis n :=
    he.trans (omegaSuffix_eq_append (Word.rep axis n) w)
  rw [hxw]
  exact hzw ▸ hz

theorem omegaChartResponse_refine_later
    (C D : OmegaFiniteResponseChart b axis) (n : TreeN)
    (hOrigin : D.origin + TreeZ.ofN n = C.origin)
    (hIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v → omegaChartTerminalAt D v)
    (x y : Word (Child b)) :
    FTree.schurSeq (omegaChartResponse D)
      (omegaRefSchedule D.terminals
        (omegaSuffixTerminals C.terminals (Word.rep axis n)))
      (omegaSuffix (Word.rep axis n) x) (omegaSuffix (Word.rep axis n) y) =
        omegaChartResponse C x y := by
  change FTree.schurSeq (FTree.freeResp D.terminals)
      (omegaRefSchedule D.terminals
        (omegaSuffixTerminals C.terminals (Word.rep axis n)))
      (omegaSuffix (Word.rep axis n) x) (omegaSuffix (Word.rep axis n) y) =
      FTree.freeResp C.terminals x y
  calc
    FTree.schurSeq (FTree.freeResp D.terminals)
        (omegaRefSchedule D.terminals
          (omegaSuffixTerminals C.terminals (Word.rep axis n)))
        (omegaSuffix (Word.rep axis n) x) (omegaSuffix (Word.rep axis n) y) =
      FTree.freeResp (omegaSuffixTerminals C.terminals (Word.rep axis n))
        (omegaSuffix (Word.rep axis n) x) (omegaSuffix (Word.rep axis n) y) :=
        omegaRefSchedule_freeResp D.terminals
          (omegaSuffixTerminals C.terminals (Word.rep axis n))
          (omegaChartSupport_incl_later C D n hOrigin hIncl)
          (omegaSuffix (Word.rep axis n) x) (omegaSuffix (Word.rep axis n) y)
    _ = FTree.freeResp C.terminals x y :=
      freeResp_suffix C.terminals (Word.rep axis n) x y

theorem omegaChartResponse_refine_comparable
    (C D : OmegaFiniteResponseChart b axis)
    (hIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v → omegaChartTerminalAt D v) :
    (∃ n : TreeN, C.origin + TreeZ.ofN n = D.origin ∧
      ∀ x y : Word (Child b),
        FTree.schurSeq
          (FTree.freeResp (omegaSuffixTerminals D.terminals (Word.rep axis n)))
          (omegaRefSchedule (omegaSuffixTerminals D.terminals (Word.rep axis n))
            C.terminals) x y = omegaChartResponse C x y) ∨
    (∃ n : TreeN, D.origin + TreeZ.ofN n = C.origin ∧
      ∀ x y : Word (Child b),
        FTree.schurSeq (omegaChartResponse D)
          (omegaRefSchedule D.terminals
            (omegaSuffixTerminals C.terminals (Word.rep axis n)))
          (omegaSuffix (Word.rep axis n) x) (omegaSuffix (Word.rep axis n) y) =
            omegaChartResponse C x y) := by
  cases omegaChartOrigin_comparable C D with
  | inl h =>
      obtain ⟨n, hn⟩ := h
      exact Or.inl ⟨n, hn, fun x y =>
        omegaChartResponse_refine_earlier C D n hn hIncl x y⟩
  | inr h =>
      obtain ⟨n, hn⟩ := h
      exact Or.inr ⟨n, hn, fun x y =>
        omegaChartResponse_refine_later C D n hn hIncl x y⟩

end Rootless
end LocalStar
