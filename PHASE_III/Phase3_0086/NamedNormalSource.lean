import Phase3_0085.GalerkinWitness
import Rootless_Global.G545HaarNamedLimitTruncation
import LocalStar.BarycentricFlowCauchy
import TreeAnalysis.CompletenessStrength

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
variable (A : OmegaHaarNamedEnergyCauchy p)
local notation "X" => omegaHaarNamedEnergy_class p A
local notation "coord" => r164EdgeCoord p X
local notation "nameE" => omegaHaarNamedEnergyLimit_edgeName p A

theorem p3cj_named_edge_rep (e : OmegaOrientedEdge TreeN.zero) : TreeR.mkR (nameE e) = coord e := by
  rw [r164EdgeCoord_drop]
  exact omegaHaarNamedEnergyLimit_edgeName_rep p A e

def p3cjNormalSourceName (w : Word (Child (TreeN.succ b))) : CSeq QStar :=
  let v := omegaSelectedWordNode TreeN.zero root w
  addSeq (negSeq (nameE (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)))
    (SComplex.sumSeqL (omegaMarkedStarEdges v (omegaSelectedChildIndices b)) nameE)

theorem p3cj_normal_source_name_rep (w : Word (Child (TreeN.succ b))) :
    TreeR.mkR (p3cjNormalSourceName p root b A w) =
      omegaHaarCompletion_pair p X (p3ciSectorNormal p root b w) := by
  unfold p3ciSectorNormal
  rw [p3bx_marked_pair_formula]
  change TreeR.mkR (addSeq (negSeq (nameE (omegaParent TreeN.zero (omegaSelectedWordNode TreeN.zero root w),
    omegaIncoming TreeN.zero (omegaSelectedWordNode TreeN.zero root w))))
      (SComplex.sumSeqL (omegaMarkedStarEdges (omegaSelectedWordNode TreeN.zero root w) (omegaSelectedChildIndices b)) nameE)) = _
  rw [← TreeR.add_mk,← TreeR.neg_mk,p3cj_named_edge_rep,← SComplex.sumRL_mkR]
  apply congrArg (fun z => -(coord (omegaParent TreeN.zero (omegaSelectedWordNode TreeN.zero root w),
    omegaIncoming TreeN.zero (omegaSelectedWordNode TreeN.zero root w))) + z)
  exact SComplex.sumRL_congr _ (fun e _ => p3cj_named_edge_rep p A e)

def p3cjRationalSourceAt (k : TreeN) (w : Word (Child (TreeN.succ b))) : QStar :=
  TreeR.approxAt (p3cjNormalSourceName p root b A w) k

theorem p3cj_rational_source_close (k : TreeN) (w : Word (Child (TreeN.succ b))) :
    TreeR.RClose (omegaHaarCompletion_pair p X (p3ciSectorNormal p root b w))
      (TreeR.ofQ (p3cjRationalSourceAt p root b A k w)) (eps (K := QStar) k) := by
  rw [← p3cj_normal_source_name_rep p root b A w]
  exact TreeR.approxAt_close _ _

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cj_named_edge_rep
#print axioms LocalStar.Rootless.p3cjNormalSourceName
#print axioms LocalStar.Rootless.p3cj_normal_source_name_rep
#print axioms LocalStar.Rootless.p3cjRationalSourceAt
#print axioms LocalStar.Rootless.p3cj_rational_source_close
