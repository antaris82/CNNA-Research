import Rootless_Global.G321CommonCutMixedDtN

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaFixedSectorDtNForm (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero) (n : TreeN)
    (A B : TreeN → QStar) : TreeR QStar :=
  TreeR.ofQ (omegaCutFiniteDtNCross a
    (omegaBalancedSidePotential (TreeN.succ b) z label A)
    (omegaBalancedSidePotential (TreeN.succ b) z label B)
    (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
      (TreeN.succ (TreeN.succ b)) n))

theorem omegaFixedSectorDtNForm_converges (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero) (A B : TreeN → QStar) :
    TreeR.ConvergesTo (fun n => omegaFixedSectorDtNForm b z label hl a n A B)
      (omegaBalancedCrossEnergy b z label hl A B) :=
  omegaBalancedCommonCut_mixedDtN_converges b z label hl A B a

theorem omegaFixedSectorDtNForm_comm (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero) (n : TreeN)
    (A B : TreeN → QStar) :
    omegaFixedSectorDtNForm b z label hl a n A B =
      omegaFixedSectorDtNForm b z label hl a n B A := by
  let F := omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
    (TreeN.succ (TreeN.succ b)) n
  let vs := a :: omegaGradientSupportTerminals F
  let ha : InL a vs := Or.inl rfl
  change TreeR.ofQ (omegaIndependentBoundaryCurrentValue a vs ha
    (omegaFiniteCutTruncation a F (omegaBalancedSidePotential (TreeN.succ b) z label A))
    (omegaFiniteCutTruncation a F (omegaBalancedSidePotential (TreeN.succ b) z label B))) = _
  rw [omegaFiniteBoundaryValue_comm]
  rfl

theorem omegaFixedSectorDtNForm_add_left (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero) (n : TreeN)
    (A B C : TreeN → QStar) :
    omegaFixedSectorDtNForm b z label hl a n (fun c => A c + B c) C =
      omegaFixedSectorDtNForm b z label hl a n A C +
        omegaFixedSectorDtNForm b z label hl a n B C := by
  let F := omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
    (TreeN.succ (TreeN.succ b)) n
  let vs := a :: omegaGradientSupportTerminals F
  let ha : InL a vs := Or.inl rfl
  change TreeR.ofQ (omegaIndependentBoundaryCurrentValue a vs ha
    (omegaFiniteCutTruncation a F (omegaBalancedSidePotential (TreeN.succ b) z label (fun c => A c + B c)))
    (omegaFiniteCutTruncation a F (omegaBalancedSidePotential (TreeN.succ b) z label C))) = _
  rw [omegaBalancedSidePotential_add, omegaFiniteCutTruncation_add a F
    (omegaSectorEdgeCut_nodup _ _ _ _), omegaFiniteBoundaryValue_add_source, TreeR.ofQ_add]
  rfl

theorem omegaFixedSectorDtNForm_add_right (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero) (n : TreeN)
    (A B C : TreeN → QStar) :
    omegaFixedSectorDtNForm b z label hl a n A (fun c => B c + C c) =
      omegaFixedSectorDtNForm b z label hl a n A B +
        omegaFixedSectorDtNForm b z label hl a n A C := by
  rw [omegaFixedSectorDtNForm_comm b z label hl a n A _,
    omegaFixedSectorDtNForm_add_left,
    omegaFixedSectorDtNForm_comm b z label hl a n B A,
    omegaFixedSectorDtNForm_comm b z label hl a n C A]

end Rootless
end LocalStar
