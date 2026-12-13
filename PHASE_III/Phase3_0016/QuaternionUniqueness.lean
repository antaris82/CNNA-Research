import Phase3_0015.QuaternionReadout
import LocalStar.TransverseQuaternion
import LocalStar.ResponseLorentzB13GenesisHistoryZorn

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Zorn Energy FTree Ground

def p3pDiagonalQuatCoordinates (s t v : TreeR QStar) (q : Quat.H4 QStar) : R175Coordinates :=
  ⟨TreeR.ofQ q.a,s*TreeR.ofQ q.x1,t*TreeR.ofQ q.x2,v*TreeR.ofQ q.x3⟩

theorem p3p_diagonal_quat_unique (s t v : TreeR QStar)
    (h1 : p3pDiagonalQuatCoordinates s t v (Quat.toH Quat.e1) = ⟨𝟘,𝟙,𝟘,𝟘⟩)
    (h2 : p3pDiagonalQuatCoordinates s t v (Quat.toH Quat.e2) = ⟨𝟘,𝟘,𝟙,𝟘⟩)
    (h3 : p3pDiagonalQuatCoordinates s t v (Quat.toH (Quat.qmul (Zorn.histVol Zorn.ordId) Quat.e1 Quat.e2)) = ⟨𝟘,𝟘,𝟘,𝟙⟩) :
    s = 𝟙 ∧ t = 𝟙 ∧ v = -𝟙 := by
  rw [Quat.toH_e1] at h1
  rw [Quat.toH_e2] at h2
  rw [Quat.qmul_e1_e2,PLie.b20_canonical_zorn_orientation] at h3
  have h1' := congrArg (fun v : R175Coordinates => v.y2) h1
  have h2' := congrArg (fun v : R175Coordinates => v.y3) h2
  have h3' := congrArg (fun v : R175Coordinates => v.y4) h3
  change s*TreeR.ofQ 𝟙 = 𝟙 at h1'
  change t*TreeR.ofQ 𝟙 = 𝟙 at h2'
  change v*TreeR.ofQ (-𝟙) = 𝟙 at h3'
  rw [TreeR.ofQ_one,mul_one] at h1' h2'
  rw [TreeR.ofQ_neg,TreeR.ofQ_one,mul_neg,mul_one] at h3'
  have h := congrArg (fun z : TreeR QStar => -z) h3'
  change -(-v) = -𝟙 at h
  rw [neg_neg] at h
  exact ⟨h1',h2',h⟩

theorem p3p_diagonal_quat_transport (q : Quat.H4 QStar) :
    p3pDiagonalQuatCoordinates 𝟙 𝟙 (-𝟙) q = p3mQuatCoordinates q := by
  unfold p3pDiagonalQuatCoordinates p3mQuatCoordinates
  rw [one_mul,one_mul,neg_mul,one_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pDiagonalQuatCoordinates
#print axioms LocalStar.Rootless.p3p_diagonal_quat_unique
#print axioms LocalStar.Rootless.p3p_diagonal_quat_transport
