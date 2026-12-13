import Rootless_Global.G0h2aSuffixTreeTransport

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

theorem omegaSuffixTerminals_memB_eq (B : Ground.Terminals b)
    (p u : Word (Child b)) :
    (omegaSuffixTerminals B p).memB (omegaSuffix p u) = B.memB u := by
  cases h : B.memB u with
  | true =>
    exact LocalStar.memB_true ((omegaSuffixTerminals_mem_shift B p u).mpr
      ((LocalStar.memB_iff _ _).mp h))
  | false =>
    apply LocalStar.memB_false
    intro hh
    have hm : B.memB u = true := LocalStar.memB_true
      ((omegaSuffixTerminals_mem_shift B p u).mp hh)
    rw [h] at hm
    exact nomatch hm

theorem omegaSuffixFTree_BNonempty (p : Word (Child b))
    (T : FTree b) (B : Ground.Terminals b)
    (hB : FTree.BNonempty T B.memB) :
    FTree.BNonempty (omegaSuffixFTree p T) (omegaSuffixTerminals B p).memB := by
  obtain ⟨u, hu, hb⟩ := hB
  exact ⟨omegaSuffix p u, (omegaSuffixFTree_mem_iff p T u).mpr hu,
    by rw [omegaSuffixTerminals_memB_eq B p u]; exact hb⟩

theorem omegaSuffixFTree_ValidSchedule (p : Word (Child b))
    (T : FTree b) (B : Ground.Terminals b)
    {l : List (Word (Child b))} (hl : FTree.ValidSchedule T B.memB l) :
    FTree.ValidSchedule (omegaSuffixFTree p T) (omegaSuffixTerminals B p).memB
      (mapL (omegaSuffix p) l) := by
  constructor
  · exact nodup_mapL_inj (omegaSuffix p)
      (fun _ _ h => omegaSuffix_injective p h) l hl.1
  · intro z
    constructor
    · intro hz
      obtain ⟨u, hu, e⟩ := inL_mapL_inv hz
      rw [e]
      have hh := (hl.2 u).mp hu
      exact ⟨(omegaSuffixFTree_mem_iff p T u).mpr hh.1,
        by rw [omegaSuffixTerminals_memB_eq B p u]; exact hh.2⟩
    · intro hz
      obtain ⟨u, hu, e⟩ := inL_mapL_inv hz.1
      have hb : B.memB u = false := by
        have hm : (omegaSuffixTerminals B p).memB (omegaSuffix p u) = false := by
          rw [← e]
          exact hz.2
        rw [omegaSuffixTerminals_memB_eq B p u] at hm
        exact hm
      rw [e]
      exact inL_mapL (omegaSuffix p) ((hl.2 u).mpr ⟨hu, hb⟩)

theorem omegaSuffix_schurStep (p : Word (Child b))
    (K K' : FTree.WOp b)
    (hK : ∀ x y, K' (omegaSuffix p x) (omegaSuffix p y) = K x y)
    (v x y : Word (Child b)) :
    FTree.schurStep K' (omegaSuffix p v) (omegaSuffix p x) (omegaSuffix p y) =
      FTree.schurStep K v x y := by
  unfold FTree.schurStep
  rw [hK x y, hK x v, hK v y, hK v v]

theorem omegaSuffix_schurSeq (p : Word (Child b))
    (l : List (Word (Child b))) :
    ∀ (K K' : FTree.WOp b)
      (_hK : ∀ x y, K' (omegaSuffix p x) (omegaSuffix p y) = K x y),
      ∀ x y : Word (Child b),
        FTree.schurSeq K' (mapL (omegaSuffix p) l) (omegaSuffix p x) (omegaSuffix p y) =
          FTree.schurSeq K l x y := by
  induction l with
  | nil =>
    intro K K' hK x y
    exact hK x y
  | cons v l ih =>
    intro K K' hK x y
    change FTree.schurSeq (FTree.schurStep K' (omegaSuffix p v))
        (mapL (omegaSuffix p) l) (omegaSuffix p x) (omegaSuffix p y) =
      FTree.schurSeq (FTree.schurStep K v) l x y
    exact ih (FTree.schurStep K v) (FTree.schurStep K' (omegaSuffix p v))
      (fun a c => omegaSuffix_schurStep p K K' hK v a c) x y

theorem omegaSuffixFTree_schurSeq (p : Word (Child b))
    (T : FTree b) (l : List (Word (Child b))) (x y : Word (Child b)) :
    FTree.schurSeq (FTree.lapT (omegaSuffixFTree p T))
      (mapL (omegaSuffix p) l) (omegaSuffix p x) (omegaSuffix p y) =
    FTree.schurSeq (FTree.lapT T) l x y :=
  omegaSuffix_schurSeq p l (FTree.lapT T) (FTree.lapT (omegaSuffixFTree p T))
    (omegaSuffixFTree_lapT p T) x y

theorem omegaSuffixFTree_dtnMat (p : Word (Child b))
    (T : FTree b) (B : Ground.Terminals b)
    (hterm : ∀ u, InL u B.list → InL u T.verts)
    (x y : Word (Child b)) :
    FTree.dtnMat (omegaSuffixFTree p T) (omegaSuffixTerminals B p).memB
      (omegaSuffix p x) (omegaSuffix p y) = FTree.dtnMat T B.memB x y := by
  have hB : FTree.BNonempty T B.memB := by
    obtain ⟨u, hu⟩ := B.nonempty
    exact ⟨u, hterm u hu, LocalStar.memB_true hu⟩
  have hl := interiorSchedule_valid T B
  calc
    FTree.dtnMat (omegaSuffixFTree p T) (omegaSuffixTerminals B p).memB
        (omegaSuffix p x) (omegaSuffix p y) =
      FTree.schurSeq (FTree.lapT (omegaSuffixFTree p T))
        (mapL (omegaSuffix p) (interiorSchedule T B)) (omegaSuffix p x) (omegaSuffix p y) :=
      (FTree.schur_eq_dtn (omegaSuffixFTree p T)
        (omegaSuffixFTree_BNonempty p T B hB)
        (omegaSuffixFTree_ValidSchedule p T B hl)
        (omegaSuffix p x) (omegaSuffix p y)).symm
    _ = FTree.schurSeq (FTree.lapT T) (interiorSchedule T B) x y :=
      omegaSuffixFTree_schurSeq p T (interiorSchedule T B) x y
    _ = FTree.dtnMat T B.memB x y := FTree.schur_eq_dtn T hB hl x y

theorem freeResp_suffix (B : Ground.Terminals b)
    (p x y : Word (Child b)) :
    FTree.freeResp (omegaSuffixTerminals B p) (omegaSuffix p x) (omegaSuffix p y) =
      FTree.freeResp B x y := by
  have hterm : ∀ u, InL u B.list → InL u (FTree.hull B).verts :=
    fun u hu => FTree.hull_contains B hu
  have hnew : ∀ z, InL z (omegaSuffixTerminals B p).list →
      InL z (omegaSuffixFTree p (FTree.hull B)).verts := by
    intro z hz
    obtain ⟨u, hu, e⟩ := inL_mapL_inv hz
    rw [e]
    exact inL_mapL (omegaSuffix p) (hterm u hu)
  calc
    FTree.freeResp (omegaSuffixTerminals B p) (omegaSuffix p x) (omegaSuffix p y) =
        FTree.dtnMat (omegaSuffixFTree p (FTree.hull B))
          (omegaSuffixTerminals B p).memB (omegaSuffix p x) (omegaSuffix p y) :=
      (FTree.dtnMat_eq_freeResp (omegaSuffixTerminals B p) hnew
        (omegaSuffix p x) (omegaSuffix p y)).symm
    _ = FTree.dtnMat (FTree.hull B) B.memB x y :=
      omegaSuffixFTree_dtnMat p (FTree.hull B) B hterm x y
    _ = FTree.freeResp B x y := rfl

theorem omegaSuffix_eq_append (p w : Word (Child b)) :
    omegaSuffix p w = w ++ p := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change c :: omegaSuffix p w = c :: (w ++ p)
    rw [ih]

theorem omegaChartResponse_rebase
    {axis : Child b}
    (C D : OmegaFiniteResponseChart b axis) (n : TreeN)
    (hOrigin : C.origin + TreeZ.ofN n = D.origin)
    (hSupport : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v ↔ omegaChartTerminalAt D v)
    (x y : Word (Child b)) :
    omegaChartResponse C (x ++ Word.rep axis n) (y ++ Word.rep axis n) =
      omegaChartResponse D x y := by
  let p : Word (Child b) := Word.rep axis n
  have heq : ∀ z : Word (Child b),
      InL z C.terminals.list ↔
        InL z (omegaSuffixTerminals D.terminals p).list := by
    intro z
    constructor
    · intro hz
      have hsD : omegaChartTerminalAt D (omegaChartVertex C z) :=
        (hSupport _).mp ⟨z, hz, rfl⟩
      obtain ⟨w, hw, he⟩ := hsD
      have hzw : z = w ++ Word.rep axis n :=
        (omegaChartVertex_rebase_iff C D n hOrigin z w).mp he.symm
      apply (omegaSuffixTerminals_mem_iff D.terminals p z).mpr
      refine ⟨w, hw, ?_⟩
      calc
        z = w ++ Word.rep axis n := hzw
        _ = omegaSuffix p w := (omegaSuffix_eq_append p w).symm
    · intro hz
      obtain ⟨w, hw, he⟩ :=
        (omegaSuffixTerminals_mem_iff D.terminals p z).mp hz
      have hnew : InL (w ++ Word.rep axis n) C.terminals.list :=
        (omegaChartSupport_rebase_iff C D n hOrigin hSupport w).mp hw
      have hzw : z = w ++ Word.rep axis n :=
        he.trans (omegaSuffix_eq_append p w)
      rw [hzw]
      exact hnew
  change FTree.freeResp C.terminals (x ++ Word.rep axis n)
      (y ++ Word.rep axis n) = FTree.freeResp D.terminals x y
  calc
    FTree.freeResp C.terminals (x ++ Word.rep axis n)
        (y ++ Word.rep axis n) =
      FTree.freeResp C.terminals (omegaSuffix p x) (omegaSuffix p y) := by
        rw [omegaSuffix_eq_append p x, omegaSuffix_eq_append p y]
    _ = FTree.freeResp (omegaSuffixTerminals D.terminals p)
          (omegaSuffix p x) (omegaSuffix p y) :=
      SComplex.freeResp_enum_indep heq (omegaSuffix p x) (omegaSuffix p y)
    _ = FTree.freeResp D.terminals x y := freeResp_suffix D.terminals p x y

theorem omegaChartResponse_common_omega_entry
    {axis : Child b}
    (C D : OmegaFiniteResponseChart b axis)
    (hSupport : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v ↔ omegaChartTerminalAt D v)
    (x y x' y' : Word (Child b))
    (hx : omegaChartVertex C x = omegaChartVertex D x')
    (hy : omegaChartVertex C y = omegaChartVertex D y') :
    omegaChartResponse C x y = omegaChartResponse D x' y' := by
  cases omegaChartOrigin_comparable C D with
  | inl h =>
    obtain ⟨n, hn⟩ := h
    have hxx : x = x' ++ Word.rep axis n :=
      (omegaChartVertex_rebase_iff C D n hn x x').mp hx
    have hyy : y = y' ++ Word.rep axis n :=
      (omegaChartVertex_rebase_iff C D n hn y y').mp hy
    rw [hxx, hyy]
    exact omegaChartResponse_rebase C D n hn hSupport x' y'
  | inr h =>
    obtain ⟨n, hn⟩ := h
    have hxx : x' = x ++ Word.rep axis n :=
      (omegaChartVertex_rebase_iff D C n hn x' x).mp hx.symm
    have hyy : y' = y ++ Word.rep axis n :=
      (omegaChartVertex_rebase_iff D C n hn y' y).mp hy.symm
    rw [hxx, hyy]
    exact (omegaChartResponse_rebase D C n hn
      (fun v => (hSupport v).symm) x y).symm

end Rootless
end LocalStar
