import LocalStar.FreeTrace

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

theorem finiteSchur_terminalFreeExtension {S T : FTree b}
    (hsub : ∀ x, InL x S.verts → InL x T.verts)
    {B : Word (Child b) → Bool}
    (hterm : ∀ x, InL x T.verts → B x = true → InL x S.verts)
    (hB : FTree.BNonempty S B)
    {lS lT : List (Word (Child b))}
    (hS : FTree.ValidSchedule S B lS)
    (hT : FTree.ValidSchedule T B lT)
    (x y : Word (Child b)) :
    FTree.schurSeq (FTree.lapT T) lT x y =
      FTree.schurSeq (FTree.lapT S) lS x y := by
  calc
    FTree.schurSeq (FTree.lapT T) lT x y = FTree.dtnMat T B x y :=
      FTree.schur_eq_dtn T (FTree.bnonempty_sub hsub hB) hT x y
    _ = FTree.dtnMat S B x y :=
      FTree.dtnMat_sub_trace hsub hterm hB x y
    _ = FTree.schurSeq (FTree.lapT S) lS x y :=
      (FTree.schur_eq_dtn S hB hS x y).symm

theorem finiteSchur_commonTerminals
    (B : Ground.Terminals b) {S T : FTree b}
    (hS : ∀ x, InL x B.list → InL x S.verts)
    (hT : ∀ x, InL x B.list → InL x T.verts)
    {lS lT : List (Word (Child b))}
    (hs : FTree.ValidSchedule S B.memB lS)
    (ht : FTree.ValidSchedule T B.memB lT)
    (x y : Word (Child b)) :
    FTree.schurSeq (FTree.lapT S) lS x y =
      FTree.schurSeq (FTree.lapT T) lT x y := by
  have hBS : FTree.BNonempty S B.memB := by
    obtain ⟨z, hz⟩ := B.nonempty
    exact ⟨z, hS z hz, memB_true hz⟩
  have hBT : FTree.BNonempty T B.memB := by
    obtain ⟨z, hz⟩ := B.nonempty
    exact ⟨z, hT z hz, memB_true hz⟩
  calc
    FTree.schurSeq (FTree.lapT S) lS x y = FTree.dtnMat S B.memB x y :=
      FTree.schur_eq_dtn S hBS hs x y
    _ = FTree.dtnMat T B.memB x y :=
      FTree.dtnMat_two_trees B hS hT x y
    _ = FTree.schurSeq (FTree.lapT T) lT x y :=
      (FTree.schur_eq_dtn T hBT ht x y).symm

end Rootless
end LocalStar

