import Phase3_0068.OutgoingCoherence
import ConsolidatedR53.HaarReflectionIsometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "sc" => omegaHaarCompletion_scale p
local notation "ad" => omegaHaarCompletion_add p

def p3brLineProject (A : H) (t : TreeR QStar) (U : H) : H := sc (t * E A U) A

theorem p3br_line_selfAdjoint (A : H) (t : TreeR QStar) : R165SelfAdjoint p (p3brLineProject p A t) := by
  intro U V
  unfold p3brLineProject
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p U A]
  calc
    (t * E A U) * E A V = t * (E A U * E A V) := mul_assoc _ _ _
    _ = t * (E A V * E A U) := congrArg (fun q => t*q) (mul_comm _ _)
    _ = (t * E A V) * E A U := (mul_assoc _ _ _).symm

theorem p3br_line_idem (A : H) (t : TreeR QStar) (h : t * E A A = 𝟙) (U : H) :
    p3brLineProject p A t (p3brLineProject p A t U) = p3brLineProject p A t U := by
  unfold p3brLineProject
  rw [omegaHaarCompletion_pair_scale_right]
  have he : (t * E A U) * E A A = E A U := by
    rw [mul_comm t (E A U),mul_assoc,h,mul_one]
  rw [he]

def p3brNormalTransport (A B : H) (t : TreeR QStar) (U : H) : H :=
  r165ProjectorReflection p (p3brLineProject p B 𝟙)
    (r165ProjectorReflection p (p3brLineProject p (ad A B) t) U)

def p3brNormalReturn (A B : H) (t : TreeR QStar) (U : H) : H :=
  r165ProjectorReflection p (p3brLineProject p (ad A B) t)
    (r165ProjectorReflection p (p3brLineProject p B 𝟙) U)

theorem p3br_normal_transport_pair (A B : H) (t : TreeR QStar) (hb : E B B = 𝟙)
    (ht : t * E (ad A B) (ad A B) = 𝟙) (U V : H) :
    E (p3brNormalTransport p A B t U) (p3brNormalTransport p A B t V) = E U V := by
  unfold p3brNormalTransport
  have hB : 𝟙 * E B B = 𝟙 := by rw [one_mul,hb]
  rw [r53_projector_reflection_pair_isometry p _ (p3br_line_selfAdjoint p B 𝟙) (p3br_line_idem p B 𝟙 hB),
    r53_projector_reflection_pair_isometry p _ (p3br_line_selfAdjoint p (ad A B) t) (p3br_line_idem p (ad A B) t ht)]

theorem p3br_normal_transport_return (A B : H) (t : TreeR QStar) (hb : E B B = 𝟙)
    (ht : t * E (ad A B) (ad A B) = 𝟙) (U : H) :
    p3brNormalReturn p A B t (p3brNormalTransport p A B t U) = U := by
  unfold p3brNormalReturn p3brNormalTransport
  have hB : 𝟙 * E B B = 𝟙 := by rw [one_mul,hb]
  rw [r177Reflection_involution p _ (p3br_line_selfAdjoint p B 𝟙) (p3br_line_idem p B 𝟙 hB),
    r177Reflection_involution p _ (p3br_line_selfAdjoint p (ad A B) t) (p3br_line_idem p (ad A B) t ht)]

theorem p3br_normal_transport_forward (A B : H) (t : TreeR QStar) (ha : E A A = 𝟙) (hb : E B B = 𝟙)
    (ht : t * E (ad A B) (ad A B) = 𝟙) : p3brNormalTransport p A B t A = B := by
  have he : E (ad A B) A = E (ad A B) B := by
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,ha,hb,
      omegaHaarCompletion_pair_comm p B A,add_comm]
  have hc : omegaRealTwo * (t * E (ad A B) A) = 𝟙 := by
    rw [omegaHaarCompletion_pair_add_right,← he,← omegaRealTwo_mul_eq_add] at ht
    rw [← mul_assoc,mul_comm omegaRealTwo t,mul_assoc]
    exact ht
  have h1 : r165ProjectorReflection p (p3brLineProject p (ad A B) t) A = B := by
    apply omegaHaarCompletion_pair_ext p
    intro Y
    rw [r177Reflection_pair_right]
    unfold p3brLineProject
    rw [omegaHaarCompletion_pair_scale_right,← mul_assoc,hc,one_mul,omegaHaarCompletion_pair_add_right,
      add_comm (E Y A),add_assoc,add_neg_cancel,add_zero]
  have h2 : p3brLineProject p B 𝟙 B = B := by
    unfold p3brLineProject
    rw [hb,mul_one,omegaHaarCompletion_scale_one]
  unfold p3brNormalTransport
  rw [h1]
  apply omegaHaarCompletion_pair_ext p
  intro Y
  exact r176Reflection_pair_image p _ Y B h2

theorem p3br_normal_transport_complement (A B : H) (t : TreeR QStar) (ha : E A A = 𝟙) (hb : E B B = 𝟙)
    (ht : t * E (ad A B) (ad A B) = 𝟙) (U : H) :
    E (p3brNormalTransport p A B t U) B = E U A := by
  calc
    E (p3brNormalTransport p A B t U) B = E (p3brNormalTransport p A B t U) (p3brNormalTransport p A B t A) :=
      congrArg (E (p3brNormalTransport p A B t U)) (p3br_normal_transport_forward p A B t ha hb ht).symm
    _ = E U A := p3br_normal_transport_pair p A B t hb ht U A

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3brLineProject
#print axioms LocalStar.Rootless.p3br_line_selfAdjoint
#print axioms LocalStar.Rootless.p3br_line_idem
#print axioms LocalStar.Rootless.p3brNormalTransport
#print axioms LocalStar.Rootless.p3brNormalReturn
#print axioms LocalStar.Rootless.p3br_normal_transport_pair
#print axioms LocalStar.Rootless.p3br_normal_transport_return
#print axioms LocalStar.Rootless.p3br_normal_transport_forward
#print axioms LocalStar.Rootless.p3br_normal_transport_complement
