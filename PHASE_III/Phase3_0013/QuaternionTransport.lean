import Phase3_0012.FrameResponse
import LocalStar.TransverseQuaternion
import LocalStar.ResponseLorentzB13GenesisHistoryZorn
import Rootless_Global.G644HaarBivectorCoordinateBridge

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3mQuatCoordinates (q : Quat.H4 QStar) : R175Coordinates :=
  ⟨TreeR.ofQ q.a,TreeR.ofQ q.x1,TreeR.ofQ q.x2,-TreeR.ofQ q.x3⟩

def p3mQuatTransport (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (q : QStar × Zorn.TT) : R174Vector o :=
  r175Embed o (p3fFrame4 o b x ρ) (p3mQuatCoordinates (Quat.toH q))

theorem p3m_quat_J_coordinates (q : Quat.H4 QStar) :
    p3mQuatCoordinates (Quat.hmulS (-𝟙) ⟨𝟘,𝟙,𝟘,𝟘⟩ q) =
      ⟨-(p3mQuatCoordinates q).y2,(p3mQuatCoordinates q).y1,-(p3mQuatCoordinates q).y4,(p3mQuatCoordinates q).y3⟩ := by
  cases q
  simp only [p3mQuatCoordinates,Quat.hmulS,Zorn.dot3,Zorn.crs,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero,neg_zero,neg_mul,mul_neg,neg_neg,TreeR.ofQ_neg]

theorem p3m_quat_I_coordinates (q : Quat.H4 QStar) :
    p3mQuatCoordinates (Quat.hmulS (-𝟙) ⟨𝟘,𝟘,𝟙,𝟘⟩ q) =
      ⟨-(p3mQuatCoordinates q).y3,(p3mQuatCoordinates q).y4,(p3mQuatCoordinates q).y1,-(p3mQuatCoordinates q).y2⟩ := by
  cases q
  simp only [p3mQuatCoordinates,Quat.hmulS,Zorn.dot3,Zorn.crs,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero,neg_zero,neg_mul,mul_neg,neg_neg,TreeR.ofQ_neg]

theorem p3m_quat_history_J (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (q : QStar × Zorn.TT) :
    p3mQuatTransport o b x ρ (Quat.qmul (Zorn.histVol Zorn.ordId) Quat.e1 q) =
      r181ResponseEval o (p3lBivExpr o b x ρ p3lQuatJ) (p3mQuatTransport o b x ρ q) := by
  unfold p3mQuatTransport
  rw [PLie.b20_canonical_zorn_orientation,Quat.toH_qmul,Quat.toH_e1,p3m_quat_J_coordinates,p3l_frame_J_apply]

theorem p3m_quat_history_I (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (q : QStar × Zorn.TT) :
    p3mQuatTransport o b x ρ (Quat.qmul (Zorn.histVol Zorn.ordId) Quat.e2 q) =
      r181ResponseEval o (p3lBivExpr o b x ρ p3lQuatI) (p3mQuatTransport o b x ρ q) := by
  unfold p3mQuatTransport
  rw [PLie.b20_canonical_zorn_orientation,Quat.toH_qmul,Quat.toH_e2,p3m_quat_I_coordinates,p3l_frame_I_apply]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3mQuatCoordinates
#print axioms LocalStar.Rootless.p3mQuatTransport
#print axioms LocalStar.Rootless.p3m_quat_J_coordinates
#print axioms LocalStar.Rootless.p3m_quat_I_coordinates
#print axioms LocalStar.Rootless.p3m_quat_history_J
#print axioms LocalStar.Rootless.p3m_quat_history_I
