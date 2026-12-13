import Rootless_Global.G489HaarRealDirichletRecovery
import Rootless_Global.G487HaarRealBilinearCut

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaRealIncomingDrop (U : OmegaNode TreeN.zero → TreeR QStar) (v : OmegaNode TreeN.zero) : TreeR QStar :=
  omegaRealEdgeDrop U (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)

def omegaRealSectorBoundary (q : TreeN) (root : OmegaNode TreeN.zero) (U V : OmegaNode TreeN.zero → TreeR QStar) (n : TreeN) : TreeR QStar :=
  SComplex.sumRL (omegaSectorWords q n) (fun w => omegaRealIncomingDrop U (omegaSelectedWordNode TreeN.zero root w) * V (omegaSelectedWordNode TreeN.zero root w))

theorem omegaRealIncomingDrop_step (U : OmegaNode TreeN.zero → TreeR QStar) (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaRealIncomingDrop U (omegaStep TreeN.zero v c) = omegaRealEdgeDrop U (v,c) := by
  unfold omegaRealIncomingDrop
  rw [omegaParent_step,omegaIncoming_step]

theorem omegaRealSectorWords_succ_sum (q n : TreeN) (f : Word (Child q) → TreeR QStar) :
    SComplex.sumRL (omegaSectorWords q (TreeN.succ n)) f =
      SComplex.sumRL (omegaSectorWords q n) (fun w => SComplex.sumRL (Child.enum q) (fun c => f (c::w))) := by
  change SComplex.sumRL (bindL (fun c => mapL (fun w => c::w) (omegaSectorWords q n)) (Child.enum q)) f = _
  rw [SComplex.sumRL_bindL]
  calc
    _ = SComplex.sumRL (Child.enum q) (fun c => SComplex.sumRL (omegaSectorWords q n) (fun w => f (c::w))) := by
      apply SComplex.sumRL_congr
      intro c _
      exact omegaRealSum_map _ _ _
    _ = _ := SComplex.sumRL_swap (fun c w => f (c::w)) (omegaSectorWords q n) (Child.enum q)

theorem omegaRealSector_shell_green (b n : TreeN) (root : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → TreeR QStar)
    (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b)) :
    omegaRealPrimitiveCross (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n) U V =
      omegaRealSectorBoundary (TreeN.succ b) root U V n + -omegaRealSectorBoundary (TreeN.succ b) root U V (TreeN.succ n) := by
  let q := TreeN.succ b
  let L := omegaSectorWords q n
  let a := fun w : Word (Child q) => omegaSelectedWordNode TreeN.zero root w
  let I := fun w : Word (Child q) => omegaRealIncomingDrop U (a w)
  let d := fun (w : Word (Child q)) (c : Child q) => omegaRealEdgeDrop U (a w,c.idx)
  have hsum (w : Word (Child q)) : SComplex.sumRL (Child.enum q) (d w) = I w := by
    have h := hK (a w)
    unfold omegaRealSelectedNodeKirchhoff omegaSelectedChildIndices at h
    rw [omegaRealSum_map] at h
    exact h.symm
  have hlevel : omegaRealPrimitiveCross (omegaSectorLevelEdges TreeN.zero root q n) U V =
      SComplex.sumRL L (fun w => I w * V (a w) + -(SComplex.sumRL (Child.enum q) (fun c => d w c * V (a (c::w))))) := by
    unfold omegaRealPrimitiveCross omegaSectorLevelEdges
    rw [SComplex.sumRL_bindL]
    apply SComplex.sumRL_congr
    intro w _
    rw [omegaRealSum_map]
    have he : SComplex.sumRL (Child.enum q) (fun c => omegaRealEdgeDrop U (omegaSelectedPrimitiveEdge TreeN.zero root w c) * omegaRealEdgeDrop V (omegaSelectedPrimitiveEdge TreeN.zero root w c)) =
        SComplex.sumRL (Child.enum q) (fun c => V (a w) * d w c + -(d w c * V (a (c::w)))) := by
      apply SComplex.sumRL_congr
      intro c _
      change d w c * (V (a w) + -V (a (c::w))) = _
      rw [left_distrib,mul_neg,mul_comm (d w c) (V (a w))]
    rw [he,SComplex.sumRL_add,SComplex.sumRL_mul_left,SComplex.sumRL_neg,hsum,mul_comm (V (a w)) (I w)]
  rw [hlevel,SComplex.sumRL_add,SComplex.sumRL_neg]
  unfold omegaRealSectorBoundary
  rw [omegaRealSectorWords_succ_sum]
  apply congrArg (fun t => SComplex.sumRL L (fun w => I w * V (a w)) + -t)
  apply SComplex.sumRL_congr
  intro w _
  apply SComplex.sumRL_congr
  intro c _
  change d w c * V (a (c::w)) = omegaRealIncomingDrop U (a (c::w)) * V (a (c::w))
  change d w c * V (a (c::w)) = omegaRealIncomingDrop U (omegaStep TreeN.zero (a w) c.idx) * V (a (c::w))
  rw [omegaRealIncomingDrop_step]

theorem omegaRealSector_cut_green (b : TreeN) (root : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → TreeR QStar)
    (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b)) (n : TreeN) :
    omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) U V =
      omegaRealIncomingDrop U root * V root + -omegaRealSectorBoundary (TreeN.succ b) root U V n := by
  induction n with
  | nil =>
    change (𝟘 : TreeR QStar) = omegaRealIncomingDrop U root * V root + -(omegaRealIncomingDrop U root * V root + 𝟘)
    rw [add_zero,add_neg_cancel]
  | cons c n ih =>
    cases c
    change SComplex.sumRL (appL (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n)) _ = _
    rw [SComplex.sumRL_appL]
    change omegaRealPrimitiveCross (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n) U V + omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) U V = _
    rw [omegaRealSector_shell_green b n root U V hK,ih]
    let a := omegaRealSectorBoundary (TreeN.succ b) root U V n
    let t := omegaRealSectorBoundary (TreeN.succ b) root U V (TreeN.succ n)
    let r := omegaRealIncomingDrop U root * V root
    change (a + -t) + (r + -a) = r + -t
    rw [add_comm r (-a),add_add_add_comm,add_neg_cancel,zero_add,add_comm]

end Rootless
end LocalStar
