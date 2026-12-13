import Phase3_0006.ChainHilbert
import Rootless_Global.G647HaarQuaternionLieBridge
import Rootless_Global.G637HaarRotationCoordinates

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero) (F : R175Frame o)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "K" => R175Scalar

def p3ea_readH (v : H) : Quat.H4 K := r175ToHamilton (r175Coords o F v)

def p3ea_writeH (q : Quat.H4 K) : H := r175Embed o F (r175FromHamilton q)

theorem p3ea_read_writeH (q : Quat.H4 K) : p3ea_readH o F (p3ea_writeH o F q) = q := by
  unfold p3ea_readH p3ea_writeH
  rw [r175Coords_embed,r175ToHamilton_from]

def p3ea_leftH (q : Quat.H4 K) (v : H) : H :=
  p3ea_writeH o F (Quat.hmulS 𝟙 q (p3ea_readH o F v))

def p3ea_oneH : Quat.H4 K := ⟨𝟙,𝟘,𝟘,𝟘⟩

theorem p3ea_leftH_mul (q r : Quat.H4 K) (v : H) :
    p3ea_leftH o F q (p3ea_leftH o F r v) = p3ea_leftH o F (Quat.hmulS 𝟙 q r) v := by
  unfold p3ea_leftH
  rw [p3ea_read_writeH,Quat.hmulS_assoc (one_mul (𝟙 : K))]

theorem p3ea_leftH_unit (v : H) :
    p3ea_leftH o F p3ea_oneH v = p3ea_writeH o F (p3ea_readH o F v) := by
  unfold p3ea_leftH p3ea_oneH
  rw [Quat.hmulS_one_left]

theorem p3ea_leftH_faithful (q r : Quat.H4 K)
    (h : ∀ v, p3ea_leftH o F q v = p3ea_leftH o F r v) : q = r := by
  have he := congrArg (p3ea_readH o F) (h (p3ea_writeH o F p3ea_oneH))
  unfold p3ea_leftH at he
  rw [p3ea_read_writeH,p3ea_read_writeH,p3ea_read_writeH] at he
  unfold p3ea_oneH at he
  rw [Quat.hmulS_one_right,Quat.hmulS_one_right] at he
  exact he

def p3ea_complexH (z : r173RotationCoord) : Quat.H4 K := ⟨z.1,z.2,𝟘,𝟘⟩

theorem p3ea_complexH_mul (z w : r173RotationCoord) :
    p3ea_complexH (r173RotationMul z w) =
      Quat.hmulS 𝟙 (p3ea_complexH z) (p3ea_complexH w) := by
  unfold p3ea_complexH r173RotationMul Quat.hmulS Zorn.crs Zorn.dot3
  simp only [mul_zero,zero_mul,add_zero,neg_zero,mul_comm w.1 z.2]
  rw [add_comm (z.2*w.1) (z.1*w.2)]

def p3ea_dotH {T : Type} [Add T] [Mul T] (x y : Quat.H4 T) : T :=
  (x.a*y.a+x.x1*y.x1)+(x.x2*y.x2+x.x3*y.x3)

theorem p3ea_hadj_cert :
    PolyId.polyCheck (p3ea_dotH (Quat.hmulS PolyId.PE.one Quat.sQ Quat.sR) Quat.sT)
      (p3ea_dotH Quat.sR (Quat.hmulS PolyId.PE.one (Quat.conjH Quat.sQ) Quat.sT)) = true := by
  decide +kernel

theorem p3ea_hadj (q r t : Quat.H4 K) :
    p3ea_dotH (Quat.hmulS 𝟙 q r) t = p3ea_dotH r (Quat.hmulS 𝟙 (Quat.conjH q) t) :=
  PolyId.polyCheck_sound (Quat.val3 q r t 𝟙) p3ea_hadj_cert

theorem p3ea_hpair (q : Quat.H4 K) (v : H) :
    omegaHaarCompletion_pair o (p3ea_writeH o F q) v = p3ea_dotH q (p3ea_readH o F v) := by
  unfold p3ea_writeH p3ea_readH
  rw [r175Embed_pair_left,omegaHaarCompletion_pair_comm o F.a v,omegaHaarCompletion_pair_comm o F.b v,
    omegaHaarCompletion_pair_comm o F.c v,omegaHaarCompletion_pair_comm o F.d v]
  rfl

theorem p3ea_leftH_adjoint (q : Quat.H4 K) (u v : H) :
    omegaHaarCompletion_pair o (p3ea_leftH o F q u) v =
      omegaHaarCompletion_pair o u (p3ea_leftH o F (Quat.conjH q) v) := by
  rw [omegaHaarCompletion_pair_comm o u (p3ea_leftH o F (Quat.conjH q) v)]
  unfold p3ea_leftH
  rw [p3ea_hpair,p3ea_hpair,p3ea_hadj]
  unfold p3ea_dotH
  rw [mul_comm (p3ea_readH o F u).a,mul_comm (p3ea_readH o F u).x1,
    mul_comm (p3ea_readH o F u).x2,mul_comm (p3ea_readH o F u).x3]

theorem p3ea_writeH_sub (q r : Quat.H4 K) :
    omegaHaarCompletion_difference o (p3ea_writeH o F q) (p3ea_writeH o F r) =
      p3ea_writeH o F (Quat.addH q (Quat.negH r)) := by
  unfold p3ea_writeH
  rw [r175Embed_difference]
  rfl

private theorem p3ea_hneg_cert :
    Quat.checkH (Quat.hmulS PolyId.PE.one (Quat.negH Quat.sQ) Quat.sR)
      (Quat.negH (Quat.hmulS PolyId.PE.one Quat.sQ Quat.sR)) = true := by
  decide +kernel


theorem p3ea_leftH_bracket (q r : Quat.H4 K) (v : H) :
    omegaHaarOperatorBracket o (p3ea_leftH o F q) (p3ea_leftH o F r) v =
      p3ea_leftH o F (Quat.hbr 𝟙 q r) v := by
  unfold omegaHaarOperatorBracket
  rw [p3ea_leftH_mul,p3ea_leftH_mul]
  unfold p3ea_leftH Quat.hbr
  rw [p3ea_writeH_sub]
  apply congrArg (p3ea_writeH o F)
  rw [Quat.hmulS_add_right]
  have h : Quat.hmulS 𝟙 (Quat.negH (Quat.hmulS 𝟙 r q)) (p3ea_readH o F v) =
      Quat.negH (Quat.hmulS 𝟙 (Quat.hmulS 𝟙 r q) (p3ea_readH o F v)) := by
    exact Quat.eqH_of_check (Quat.val3 (Quat.hmulS 𝟙 r q) (p3ea_readH o F v) (p3ea_readH o F v) 𝟙)
      p3ea_hneg_cert
  rw [h]


end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ea_read_writeH
#print axioms LocalStar.Rootless.p3ea_leftH_mul
#print axioms LocalStar.Rootless.p3ea_leftH_unit
#print axioms LocalStar.Rootless.p3ea_leftH_faithful
#print axioms LocalStar.Rootless.p3ea_complexH_mul
#print axioms LocalStar.Rootless.p3ea_hadj
#print axioms LocalStar.Rootless.p3ea_hpair
#print axioms LocalStar.Rootless.p3ea_leftH_adjoint
#print axioms LocalStar.Rootless.p3ea_writeH_sub
#print axioms LocalStar.Rootless.p3ea_leftH_bracket
