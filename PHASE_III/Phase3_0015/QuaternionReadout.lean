import Phase3_0014.QuaternionVolume
import Phase3_0013.QuaternionTransport
import Rootless_Global.G644HaarBivectorCoordinateBridge
import LocalStar.TransverseQuaternion
import LocalStar.ResponseLorentzB13GenesisHistoryZorn
import Phase3_0006.ChainHilbert
import TreeAnalysis.RealQuotient

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Zorn Energy FTree Ground

theorem p3o_det_ofQ (a b c d e f g h i : QStar) :
    det3 (TreeR.ofQ a) (TreeR.ofQ b) (TreeR.ofQ c)
      (TreeR.ofQ d) (TreeR.ofQ e) (TreeR.ofQ f)
      (TreeR.ofQ g) (TreeR.ofQ h) (TreeR.ofQ i) = TreeR.ofQ (det3 a b c d e f g h i) := by
  unfold det3 crs
  simp only [TreeR.ofQ_add,TreeR.ofQ_mul,TreeR.ofQ_neg]

def p3oImaginaryDet (X Y Z : R175Coordinates) : TreeR QStar :=
  det3 X.y2 X.y3 X.y4 Y.y2 Y.y3 Y.y4 Z.y2 Z.y3 Z.y4

theorem p3o_quat_coordinates_volume (a b c : QStar) (x y z : Zorn.TT) :
    p3oImaginaryDet (p3mQuatCoordinates (Quat.toH (a,x))) (p3mQuatCoordinates (Quat.toH (b,y)))
      (p3mQuatCoordinates (Quat.toH (c,z))) = TreeR.ofQ ((𝟙+𝟙)*Zorn.vol x y z) := by
  unfold p3oImaginaryDet p3mQuatCoordinates Quat.toH
  change det3 (TreeR.ofQ (Quat.pc1 x)) (TreeR.ofQ (Quat.pc2 x)) (-TreeR.ofQ (Quat.pc3 x))
    (TreeR.ofQ (Quat.pc1 y)) (TreeR.ofQ (Quat.pc2 y)) (-TreeR.ofQ (Quat.pc3 y))
    (TreeR.ofQ (Quat.pc1 z)) (TreeR.ofQ (Quat.pc2 z)) (-TreeR.ofQ (Quat.pc3 z)) = _
  rw [← TreeR.ofQ_neg,← TreeR.ofQ_neg,← TreeR.ofQ_neg,p3o_det_ofQ,p3n_quat_reflected_volume]

theorem p3o_quat_product_third :
    p3mQuatCoordinates (Quat.toH (Quat.qmul (Zorn.histVol Zorn.ordId) Quat.e1 Quat.e2)) =
      ⟨𝟘,𝟘,𝟘,𝟙⟩ := by
  rw [Quat.qmul_e1_e2,PLie.b20_canonical_zorn_orientation]
  simp only [p3mQuatCoordinates,TreeR.ofQ_zero,TreeR.ofQ_neg,TreeR.ofQ_one,neg_neg]


section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "F" => p3fFrame4 o b x ρ
local notation "T" => p3mQuatTransport o b x ρ

theorem p3o_quat_transport_readout (q : QStar × Zorn.TT) :
    r175Coords o F (T q) = p3mQuatCoordinates (Quat.toH q) := by
  unfold p3mQuatTransport
  rw [r175Coords_embed]

theorem p3o_quat_transport_volume (a₀ a₁ a₂ : QStar) (u v w : Zorn.TT) :
    p3oImaginaryDet (r175Coords o F (T (a₀,u))) (r175Coords o F (T (a₁,v))) (r175Coords o F (T (a₂,w))) =
      TreeR.ofQ ((𝟙+𝟙)*Zorn.vol u v w) := by
  rw [p3o_quat_transport_readout,p3o_quat_transport_readout,p3o_quat_transport_readout,p3o_quat_coordinates_volume]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3o_det_ofQ
#print axioms LocalStar.Rootless.p3oImaginaryDet
#print axioms LocalStar.Rootless.p3o_quat_coordinates_volume
#print axioms LocalStar.Rootless.p3o_quat_product_third
#print axioms LocalStar.Rootless.p3o_quat_transport_readout
#print axioms LocalStar.Rootless.p3o_quat_transport_volume
