import Rootless_Global.G307BalancedPairGeometry
import Rootless_Global.G310SimplifiedSectorEnergy
import Rootless_Global.G290BalancedCylinderCurrent

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaSectorRootInflow (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (A : TreeN → QStar)
    (c : Child (TreeN.succ b)) : QStar :=
  -omegaBalancedCylinderCurrent b z label hl A [] c

theorem omegaSectorRootInflow_exact (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (A : TreeN → QStar)
    (c : Child (TreeN.succ b)) :
    omegaSectorRootInflow b z label hl A c =
      (𝟙 + -inv (omegaNoteArity b)) * A c.idx := by
  unfold omegaSectorRootInflow
  rw [omegaBalancedCylinderCurrent_exact]
  change -(A c.idx * omegaSectorLevelDrop b TreeN.zero 𝟙) = _
  rw [omegaUnitSectorDrop_zero, mul_neg, neg_neg, mul_comm]

theorem omegaSectorCrossEnergy_rootFlux
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A B : TreeN → QStar) :
    omegaBalancedCrossEnergy b z label hl A B =
      TreeR.ofQ (FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c =>
        A c.idx * omegaSectorRootInflow (TreeN.succ b) z label hl B c)) := by
  have hf : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c =>
      A c.idx * omegaSectorRootInflow (TreeN.succ b) z label hl B c) =
    omegaBalancedPairCross (TreeN.succ b) A B *
      (𝟙 + -inv (omegaNoteArity (TreeN.succ b))) := by
    unfold omegaBalancedPairCross
    have hh : (fun c : Child (TreeN.succ (TreeN.succ b)) =>
        A c.idx * omegaSectorRootInflow (TreeN.succ b) z label hl B c) =
        (fun c => (A c.idx * B c.idx) *
          (𝟙 + -inv (omegaNoteArity (TreeN.succ b)))) := by
      funext c
      rw [omegaSectorRootInflow_exact]
      simp only [mul_assoc, mul_comm]
    rw [hh, LocalStar.sumC_mul_right]
  rw [hf]
  unfold omegaBalancedCrossEnergy
  rw [omegaMatchedSideUnitTotal_closed, mul_assoc,
    ← mul_assoc (inv (omegaNoteArity (TreeN.succ b)))
      (omegaNoteArity (TreeN.succ b)),
    LocalStar.inv_mul_self (omegaNoteArity_ne_zero (TreeN.succ b)), one_mul]

end Rootless
end LocalStar
