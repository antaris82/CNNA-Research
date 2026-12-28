import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_Classification
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless

theorem paperA_sector_reflection_step (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (D : R252RankData p a d) (x y : TreeR QStar) :
    let z := r173RotationMul (r240ModeCoord D.l D.r) (x, y)
    omegaHaarCompletion_responseStep p a d (r252Plane D x y) = r252Plane D z.1 z.2 :=
  r240_mode_plane_step p a d D.l D.r D.U D.mode D.norm x y

#check @r250_finite_period_iff_exception
#check @r251_ordered_cross_cases
#check @r250_quarter_three_steps
#check @r250_quarter_not_three_global
#check @r250_quarter_exact_six
#print axioms paperA_sector_reflection_step
#print axioms r250_finite_period_iff_exception
#print axioms r251_ordered_cross_cases
#print axioms r250_quarter_three_steps
#print axioms r250_quarter_not_three_global
#print axioms r250_quarter_exact_six
