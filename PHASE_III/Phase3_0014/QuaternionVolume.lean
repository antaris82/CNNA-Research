import Phase3_0013.QuaternionTransport
import LocalStar.TransverseQuaternion
import LocalStar.ZornCoord
import LocalStar.ZornProduct

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

open Zorn

theorem p3n_det_reflect_third (a b c d e f g h i : QStar) :
    det3 a b (-c) d e (-f) g h (-i) = -det3 a b c d e f g h i := by
  unfold det3 crs
  simp only [left_distrib,mul_neg,neg_mul,neg_neg,neg_add]

theorem p3n_quat_reflected_volume (x y z : Zorn.TT) :
    det3 (Quat.pc1 x) (Quat.pc2 x) (-Quat.pc3 x)
      (Quat.pc1 y) (Quat.pc2 y) (-Quat.pc3 y)
      (Quat.pc1 z) (Quat.pc2 z) (-Quat.pc3 z) = (𝟙 + 𝟙) * Zorn.vol x y z := by
  rw [p3n_det_reflect_third,Quat.det_pc_vol,neg_neg]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3n_det_reflect_third
#print axioms LocalStar.Rootless.p3n_quat_reflected_volume
