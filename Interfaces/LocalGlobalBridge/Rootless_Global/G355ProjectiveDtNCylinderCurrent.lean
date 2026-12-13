import Rootless_Global.G350SectorDtNLimitOperator
import Rootless_Global.G308CylinderRefinement

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSectorLimitCylinderCharge (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (B : OmegaFiniteSectorAmplitude b) :
    Word (Child (TreeN.succ (TreeN.succ b))) → QStar :=
  omegaBalancedCylinderCharge (TreeN.succ b) z label hl
    (omegaFiniteSectorAmplitudeExtend b B)

theorem omegaSectorLimitCylinderCharge_projective
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (B : OmegaFiniteSectorAmplitude b) :
    OmegaProjectiveCylinderCurrent (TreeN.succ (TreeN.succ b))
      (omegaSectorLimitCylinderCharge b z label hl B) :=
  omegaBalancedCylinderCharge_projective (TreeN.succ b) z label hl
    (omegaFiniteSectorAmplitudeExtend b B)

theorem omegaSectorLimitCylinderCharge_refinement
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (B : OmegaFiniteSectorAmplitude b)
    {w : Word (Child (TreeN.succ (TreeN.succ b)))}
    (T : OmegaCylinderRefinement (TreeN.succ (TreeN.succ b)) w) :
    omegaCylinderRefinementSum (omegaSectorLimitCylinderCharge b z label hl B) T =
      omegaSectorLimitCylinderCharge b z label hl B w :=
  omegaBalancedCylinderCharge_refinement (TreeN.succ b) z label hl
    (omegaFiniteSectorAmplitudeExtend b B) T

theorem omegaSectorLimitCylinderCharge_refinement_independent
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (B : OmegaFiniteSectorAmplitude b)
    {w : Word (Child (TreeN.succ (TreeN.succ b)))}
    (T S : OmegaCylinderRefinement (TreeN.succ (TreeN.succ b)) w) :
    omegaCylinderRefinementSum (omegaSectorLimitCylinderCharge b z label hl B) T =
      omegaCylinderRefinementSum (omegaSectorLimitCylinderCharge b z label hl B) S := by
  rw [omegaSectorLimitCylinderCharge_refinement,
    omegaSectorLimitCylinderCharge_refinement]

theorem omegaSectorDtNLimitOperator_firstCylinder
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (B : OmegaFiniteSectorAmplitude b)
    (c : Child (TreeN.succ (TreeN.succ b))) :
    omegaSectorDtNLimitOperator b B c =
      -omegaSectorLimitCylinderCharge b z label hl B (c :: []) := by
  have h := omegaSectorDtNLimitOperator_is_rootInflow b z label hl B c
  exact h

theorem omegaSectorDtNLimitOperator_anyRefinement
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (B : OmegaFiniteSectorAmplitude b)
    (c : Child (TreeN.succ (TreeN.succ b)))
    (T : OmegaCylinderRefinement (TreeN.succ (TreeN.succ b)) (c :: [])) :
    omegaSectorDtNLimitOperator b B c +
      omegaCylinderRefinementSum (omegaSectorLimitCylinderCharge b z label hl B) T = 𝟘 := by
  rw [omegaSectorLimitCylinderCharge_refinement]
  rw [omegaSectorDtNLimitOperator_firstCylinder]
  exact neg_add_cancel _

theorem omegaSectorLimitCylinderCharge_root_balanced
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (B : OmegaFiniteSectorAmplitude b)
    (hbal : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => B c) = 𝟘)
    (T : OmegaCylinderRefinement (TreeN.succ (TreeN.succ b)) []) :
    omegaCylinderRefinementSum (omegaSectorLimitCylinderCharge b z label hl B) T = 𝟘 := by
  have he : FinSum.sumC (TreeN.succ (TreeN.succ b))
      (fun c => omegaFiniteSectorAmplitudeExtend b B c.idx) =
      FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => B c) := by
    apply FinSum.sumC_congr
    intro c
    change (if h : TreeN.PathLT c.idx (TreeN.succ (TreeN.succ b))
      then B ⟨c.idx, h⟩ else 𝟘) = B c
    rw [dite_eq_left c.lt]
  have hroot : FinSum.sumC (TreeN.succ (TreeN.succ b))
      (fun c => omegaFiniteSectorAmplitudeExtend b B c.idx) = 𝟘 := by
    rw [he]
    exact hbal
  exact omegaBalancedCylinderCharge_root_refinement_zero (TreeN.succ b)
    z label hl (omegaFiniteSectorAmplitudeExtend b B) hroot T

end Rootless
end LocalStar
