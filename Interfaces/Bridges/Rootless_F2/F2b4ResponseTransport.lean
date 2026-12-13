import Rootless_F2.F2b3LaplacianTransport
import LocalStar.Classification

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

/-- The Boolean terminal indicator agrees exactly on included old addresses. -/
theorem liftTerminalsSucc_memB_eq (B : Ground.Terminals b) (u : Word (Child b)) :
    (liftTerminalsSucc B).memB (ArityEmbedding.wordSucc u) = B.memB u := by
  cases hb : B.memB u with
  | true => exact (liftTerminalsSucc_memB_iff B u).mpr hb
  | false =>
    cases hm : (liftTerminalsSucc B).memB (ArityEmbedding.wordSucc u) with
    | false => rfl
    | true =>
      have hbad := (liftTerminalsSucc_memB_iff B u).mp hm
      rw [hb] at hbad
      exact nomatch hbad

/-- One Schur step commutes with a relabelling at all included addresses. -/
theorem schurStep_wordSucc (K : FTree.WOp b) (K' : FTree.WOp (TreeN.succ b))
    (hK : ∀ x y, K' (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) = K x y)
    (v x y : Word (Child b)) :
    FTree.schurStep K' (ArityEmbedding.wordSucc v)
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.schurStep K v x y := by
  unfold FTree.schurStep
  rw [hK x y, hK x v, hK v y, hK v v]

/-- Every finite Schur schedule commutes with the actual arity inclusion, entrywise
on old addresses. No positivity or inverse simplification is assumed. -/
theorem schurSeq_wordSucc (l : List (Word (Child b))) :
    ∀ (K : FTree.WOp b) (K' : FTree.WOp (TreeN.succ b))
      (_hK : ∀ x y, K' (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) = K x y),
      ∀ x y : Word (Child b),
        FTree.schurSeq K' (mapL ArityEmbedding.wordSucc l)
            (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
          FTree.schurSeq K l x y := by
  induction l with
  | nil =>
    intro K K' hK x y
    exact hK x y
  | cons v l ih =>
    intro K K' hK x y
    change FTree.schurSeq (FTree.schurStep K' (ArityEmbedding.wordSucc v))
        (mapL ArityEmbedding.wordSucc l) (ArityEmbedding.wordSucc x)
        (ArityEmbedding.wordSucc y) =
      FTree.schurSeq (FTree.schurStep K v) l x y
    exact ih (FTree.schurStep K v) (FTree.schurStep K' (ArityEmbedding.wordSucc v))
      (fun a c => schurStep_wordSucc K K' hK v a c) x y

/-- A valid interior enumeration remains valid under the exact simultaneous transport
of the finite tree and its terminals; no extra interior vertices are introduced. -/
theorem liftFTreeSucc_ValidSchedule (T : FTree b) (B : Ground.Terminals b)
    {l : List (Word (Child b))} (hl : FTree.ValidSchedule T B.memB l) :
    FTree.ValidSchedule (liftFTreeSucc T) (liftTerminalsSucc B).memB
      (mapL ArityEmbedding.wordSucc l) := by
  constructor
  · exact nodup_mapL_inj ArityEmbedding.wordSucc
      (fun _ _ h => ArityEmbedding.wordSucc_injective h) l hl.1
  · intro z
    constructor
    · intro hz
      obtain ⟨u, hu, e⟩ := inL_mapL_inv hz
      rw [e]
      have h := (hl.2 u).mp hu
      exact ⟨(liftFTreeSucc_mem_iff T u).mpr h.1,
        by rw [liftTerminalsSucc_memB_eq B u]; exact h.2⟩
    · intro hz
      obtain ⟨u, hu, e⟩ := inL_mapL_inv hz.1
      have hb : B.memB u = false := by
        have hm : (liftTerminalsSucc B).memB (ArityEmbedding.wordSucc u) = false := by
          rw [← e]
          exact hz.2
        rw [liftTerminalsSucc_memB_eq B u] at hm
        exact hm
      rw [e]
      exact inL_mapL ArityEmbedding.wordSucc ((hl.2 u).mpr ⟨hu, hb⟩)

/-- Explicit enumeration of the interior, using the existing finite Boolean filter. -/
def interiorSchedule (T : FTree b) (B : Ground.Terminals b) : List (Word (Child b)) :=
  filterL (fun u => !B.memB u) T.verts

/-- Every finite addressed tree admits a valid full interior Schur schedule. -/
theorem interiorSchedule_valid (T : FTree b) (B : Ground.Terminals b) :
    FTree.ValidSchedule T B.memB (interiorSchedule T B) := by
  constructor
  · exact nodup_filterL _ T.nodup
  · intro u
    change InL u (filterL (fun u => !B.memB u) T.verts) ↔
      InL u T.verts ∧ B.memB u = false
    rw [inL_filterL_iff]
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      cases hb : B.memB u with
      | false => rfl
      | true =>
        rw [hb] at h
        exact nomatch h.2
    · intro h
      exact ⟨h.1, by rw [h.2]; rfl⟩

/-- The Schur matrices of the transported finite tree agree on old addresses
for every list of old elimination vertices (whether or not it is valid). -/
theorem liftFTreeSucc_schurSeq (T : FTree b) (l : List (Word (Child b)))
    (x y : Word (Child b)) :
    FTree.schurSeq (FTree.lapT (liftFTreeSucc T))
        (mapL ArityEmbedding.wordSucc l)
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.schurSeq (FTree.lapT T) l x y :=
  schurSeq_wordSucc l (FTree.lapT T) (FTree.lapT (liftFTreeSucc T))
    (liftFTreeSucc_lapT T) x y

/-- DtN transport via one arbitrary valid finite elimination schedule. -/
theorem liftFTreeSucc_dtnMat_schedule (T : FTree b) (B : Ground.Terminals b)
    (hB : FTree.BNonempty T B.memB) {l : List (Word (Child b))}
    (hl : FTree.ValidSchedule T B.memB l) (x y : Word (Child b)) :
    FTree.dtnMat (liftFTreeSucc T) (liftTerminalsSucc B).memB
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.dtnMat T B.memB x y := by
  calc
    FTree.dtnMat (liftFTreeSucc T) (liftTerminalsSucc B).memB
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.schurSeq (FTree.lapT (liftFTreeSucc T))
        (mapL ArityEmbedding.wordSucc l)
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) :=
      (FTree.schur_eq_dtn (liftFTreeSucc T)
        (liftFTreeSucc_BNonempty T B hB)
        (liftFTreeSucc_ValidSchedule T B hl)
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y)).symm
    _ = FTree.schurSeq (FTree.lapT T) l x y :=
      liftFTreeSucc_schurSeq T l x y
    _ = FTree.dtnMat T B.memB x y :=
      FTree.schur_eq_dtn T hB hl x y

/-- The transported DtN response agrees for arbitrary finite trees containing
all selected terminals; the interior schedule is constructed, not assumed. -/
theorem liftFTreeSucc_dtnMat (T : FTree b) (B : Ground.Terminals b)
    (hterm : ∀ u, InL u B.list → InL u T.verts)
    (x y : Word (Child b)) :
    FTree.dtnMat (liftFTreeSucc T) (liftTerminalsSucc B).memB
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.dtnMat T B.memB x y := by
  have hB : FTree.BNonempty T B.memB := by
    obtain ⟨u, hu⟩ := B.nonempty
    exact ⟨u, hterm u hu, LocalStar.memB_true hu⟩
  exact liftFTreeSucc_dtnMat_schedule T B hB
    (interiorSchedule_valid T B) x y

/-- Canonical finite-terminal free responses commute with b → b+1, without
choosing a particular surrounding finite tree or a particular elimination order. -/
theorem freeResp_wordSucc (B : Ground.Terminals b) (x y : Word (Child b)) :
    FTree.freeResp (liftTerminalsSucc B)
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.freeResp B x y := by
  have hterm : ∀ u, InL u B.list → InL u (FTree.hull B).verts :=
    fun u hu => FTree.hull_contains B hu
  have htermNew : ∀ z, InL z (liftTerminalsSucc B).list →
      InL z (liftFTreeSucc (FTree.hull B)).verts := by
    intro z hz
    exact liftTerminalsSucc_supported (FTree.hull B) B hterm z hz
  calc
    FTree.freeResp (liftTerminalsSucc B)
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.dtnMat (liftFTreeSucc (FTree.hull B)) (liftTerminalsSucc B).memB
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) :=
      (FTree.dtnMat_eq_freeResp (liftTerminalsSucc B) htermNew
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y)).symm
    _ = FTree.dtnMat (FTree.hull B) B.memB x y :=
      liftFTreeSucc_dtnMat (FTree.hull B) B hterm x y
    _ = FTree.freeResp B x y := rfl

end Rootless
end LocalStar

