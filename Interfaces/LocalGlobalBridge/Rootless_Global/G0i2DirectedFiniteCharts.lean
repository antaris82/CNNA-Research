import Rootless_Global.G0i1FiniteProjective

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

def omegaTerminalUnion (B D : Ground.Terminals b) : Ground.Terminals b where
  list := appL B.list (filterL (fun x => ! B.memB x) D.list)
  nodup := by
    refine nodup_appL_of_disj B.list
      (filterL (fun x => ! B.memB x) D.list)
      B.nodup (nodup_filterL (fun x => ! B.memB x) D.nodup) ?_
    intro x hxB hxD
    have hflag : (! B.memB x) = true :=
      ((inL_filterL_iff (fun t => ! B.memB t) x D.list).mp hxD).2
    have htrue : B.memB x = true := memB_true hxB
    rw [htrue] at hflag
    exact nomatch hflag
  nonempty := by
    obtain ⟨x, hx⟩ := B.nonempty
    exact ⟨x, inL_appL_left _ hx⟩

theorem omegaTerminalUnion_mem_iff (B D : Ground.Terminals b)
    (x : Word (Child b)) :
    InL x (omegaTerminalUnion B D).list ↔
      InL x B.list ∨ InL x D.list := by
  change InL x (appL B.list (filterL (fun t => ! B.memB t) D.list)) ↔
    (InL x B.list ∨ InL x D.list)
  constructor
  · intro hx
    cases inL_appL_cases B.list (filterL (fun t => ! B.memB t) D.list) hx with
    | inl hb => exact Or.inl hb
    | inr hd =>
        exact Or.inr ((inL_filterL_iff (fun t => ! B.memB t) x D.list).mp hd).1
  · intro hx
    cases hx with
    | inl hb => exact inL_appL_left _ hb
    | inr hd =>
        cases hb : B.memB x with
        | true =>
            exact inL_appL_left _ ((memB_iff x B.list).mp hb)
        | false =>
            apply inL_appL_right B.list
            apply (inL_filterL_iff (fun t => ! B.memB t) x D.list).mpr
            refine ⟨hd, ?_⟩
            rw [hb]
            rfl

theorem omegaTerminalUnion_left (B D : Ground.Terminals b) :
    FTree.TermIncl B (omegaTerminalUnion B D) := by
  intro x hx
  exact (omegaTerminalUnion_mem_iff B D x).mpr (Or.inl hx)

theorem omegaTerminalUnion_right (B D : Ground.Terminals b) :
    FTree.TermIncl D (omegaTerminalUnion B D) := by
  intro x hx
  exact (omegaTerminalUnion_mem_iff B D x).mpr (Or.inr hx)

variable {axis : Child b}

def omegaChartJoinEarlier (C D : OmegaFiniteResponseChart b axis) (n : TreeN) :
    OmegaFiniteResponseChart b axis where
  origin := C.origin
  terminals := omegaTerminalUnion C.terminals
    (omegaSuffixTerminals D.terminals (Word.rep axis n))

theorem omegaChartJoinEarlier_support
    (C D : OmegaFiniteResponseChart b axis) (n : TreeN)
    (hOrigin : C.origin + TreeZ.ofN n = D.origin)
    (v : OmegaNode axis.idx) :
    omegaChartTerminalAt (omegaChartJoinEarlier C D n) v ↔
      omegaChartTerminalAt C v ∨ omegaChartTerminalAt D v := by
  let E := omegaChartJoinEarlier C D n
  have hco (w : Word (Child b)) :
      omegaChartVertex E w = omegaChartVertex C w :=
    omegaChartVertex_origin_eq E C rfl w
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := h
    have hmem : InL w C.terminals.list ∨
        InL w (omegaSuffixTerminals D.terminals (Word.rep axis n)).list :=
      (omegaTerminalUnion_mem_iff C.terminals
        (omegaSuffixTerminals D.terminals (Word.rep axis n)) w).mp hw
    cases hmem with
    | inl hwC =>
        exact Or.inl ⟨w, hwC, (hco w).symm.trans he⟩
    | inr hwD =>
        obtain ⟨u, hu, heWord⟩ :=
          (omegaSuffixTerminals_mem_iff D.terminals (Word.rep axis n) w).mp hwD
        have hcoord : w = u ++ Word.rep axis n :=
          heWord.trans (omegaSuffix_eq_append (Word.rep axis n) u)
        have hv : omegaChartVertex C w = omegaChartVertex D u :=
          (omegaChartVertex_rebase_iff C D n hOrigin w u).mpr hcoord
        exact Or.inr ⟨u, hu, hv.symm.trans ((hco w).symm.trans he)⟩
  · intro h
    cases h with
    | inl hc =>
        obtain ⟨w, hw, he⟩ := hc
        refine ⟨w, ?_, (hco w).trans he⟩
        exact (omegaTerminalUnion_mem_iff C.terminals
          (omegaSuffixTerminals D.terminals (Word.rep axis n)) w).mpr
          (Or.inl hw)
    | inr hd =>
        obtain ⟨u, hu, he⟩ := hd
        have hw : InL (u ++ Word.rep axis n)
            (omegaSuffixTerminals D.terminals (Word.rep axis n)).list :=
          (omegaSuffixTerminals_mem_iff D.terminals (Word.rep axis n)
            (u ++ Word.rep axis n)).mpr
            ⟨u, hu, (omegaSuffix_eq_append (Word.rep axis n) u).symm⟩
        have hv : omegaChartVertex C (u ++ Word.rep axis n) =
            omegaChartVertex D u :=
          (omegaChartVertex_rebase_iff C D n hOrigin
            (u ++ Word.rep axis n) u).mpr rfl
        refine ⟨u ++ Word.rep axis n, ?_, (hco _).trans (hv.trans he)⟩
        exact (omegaTerminalUnion_mem_iff C.terminals
          (omegaSuffixTerminals D.terminals (Word.rep axis n))
          (u ++ Word.rep axis n)).mpr (Or.inr hw)

theorem omegaChartCommonFinite
    (C D : OmegaFiniteResponseChart b axis) :
    ∃ E : OmegaFiniteResponseChart b axis,
      ∀ v : OmegaNode axis.idx,
        omegaChartTerminalAt E v ↔
          omegaChartTerminalAt C v ∨ omegaChartTerminalAt D v := by
  cases omegaChartOrigin_comparable C D with
  | inl h =>
      obtain ⟨n, hn⟩ := h
      exact ⟨omegaChartJoinEarlier C D n,
        fun v => omegaChartJoinEarlier_support C D n hn v⟩
  | inr h =>
      obtain ⟨n, hn⟩ := h
      refine ⟨omegaChartJoinEarlier D C n, ?_⟩
      intro v
      have hs := omegaChartJoinEarlier_support D C n hn v
      constructor
      · intro hv
        cases hs.mp hv with
        | inl hd => exact Or.inr hd
        | inr hc => exact Or.inl hc
      · intro hv
        cases hv with
        | inl hc => exact hs.mpr (Or.inr hc)
        | inr hd => exact hs.mpr (Or.inl hd)

def OmegaSchurRefines (C E : OmegaFiniteResponseChart b axis) : Prop :=
  (∃ n : TreeN, C.origin + TreeZ.ofN n = E.origin ∧
    ∀ x y : Word (Child b),
      FTree.schurSeq
        (FTree.freeResp (omegaSuffixTerminals E.terminals (Word.rep axis n)))
        (omegaRefSchedule (omegaSuffixTerminals E.terminals (Word.rep axis n))
          C.terminals) x y = omegaChartResponse C x y) ∨
  (∃ n : TreeN, E.origin + TreeZ.ofN n = C.origin ∧
    ∀ x y : Word (Child b),
      FTree.schurSeq (omegaChartResponse E)
        (omegaRefSchedule E.terminals
          (omegaSuffixTerminals C.terminals (Word.rep axis n)))
        (omegaSuffix (Word.rep axis n) x) (omegaSuffix (Word.rep axis n) y) =
          omegaChartResponse C x y)

theorem omegaSchurRefines_of_support
    (C E : OmegaFiniteResponseChart b axis)
    (hIncl : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v → omegaChartTerminalAt E v) :
    OmegaSchurRefines C E :=
  omegaChartResponse_refine_comparable C E hIncl

theorem omegaChartCommonSchur
    (C D : OmegaFiniteResponseChart b axis) :
    ∃ E : OmegaFiniteResponseChart b axis,
      (∀ v : OmegaNode axis.idx,
        omegaChartTerminalAt E v ↔
          omegaChartTerminalAt C v ∨ omegaChartTerminalAt D v) ∧
        OmegaSchurRefines C E ∧ OmegaSchurRefines D E := by
  obtain ⟨E, hE⟩ := omegaChartCommonFinite C D
  have hCE : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v → omegaChartTerminalAt E v := by
    intro v hv
    exact (hE v).mpr (Or.inl hv)
  have hDE : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt D v → omegaChartTerminalAt E v := by
    intro v hv
    exact (hE v).mpr (Or.inr hv)
  exact ⟨E, hE, omegaSchurRefines_of_support C E hCE,
    omegaSchurRefines_of_support D E hDE⟩

theorem omegaChartCommonResponse_unique
    (C D E F : OmegaFiniteResponseChart b axis)
    (hE : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt E v ↔
        omegaChartTerminalAt C v ∨ omegaChartTerminalAt D v)
    (hF : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt F v ↔
        omegaChartTerminalAt C v ∨ omegaChartTerminalAt D v)
    (x y x' y' : Word (Child b))
    (hx : omegaChartVertex E x = omegaChartVertex F x')
    (hy : omegaChartVertex E y = omegaChartVertex F y') :
    omegaChartResponse E x y = omegaChartResponse F x' y' := by
  have hEq : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt E v ↔ omegaChartTerminalAt F v :=
    fun v => (hE v).trans (hF v).symm
  exact omegaChartResponse_common_omega_entry E F hEq x y x' y' hx hy

end Rootless
end LocalStar
