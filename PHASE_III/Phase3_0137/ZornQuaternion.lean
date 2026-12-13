import LocalStar.TransverseQuaternion

open CSR CRing TField
namespace LocalStar.Zorn
open PolyId

def p3epEmbed {K : Type} [Neg K] (h : Quat.H4 K) : Z8 K :=
  ⟨h.a, -h.x1, -h.x2, -h.x3, h.x1, h.x2, h.x3, h.a⟩

private theorem p3ep_cert_mul :
    checkZ (zmulG (p3epEmbed Quat.sQ) (p3epEmbed Quat.sR))
      (p3epEmbed (Quat.hmulS PE.one Quat.sQ Quat.sR)) = true := by decide +kernel

private theorem p3ep_cert_norm :
    polyCheck (normG (p3epEmbed Quat.sQ)) (Quat.normH Quat.sQ) = true := by decide +kernel

theorem p3ep_embed_mul {K : Type} [CRing K] (h k : Quat.H4 K) :
    zmulG (p3epEmbed h) (p3epEmbed k) = p3epEmbed (Quat.hmulS 𝟙 h k) :=
  eqZ_of_check (lookup (Quat.toLH h ++ Quat.toLH k)) p3ep_cert_mul

theorem p3ep_embed_norm {K : Type} [CRing K] (h : Quat.H4 K) :
    normG (p3epEmbed h) = Quat.normH h :=
  polyCheck_sound (lookup (Quat.toLH h)) p3ep_cert_norm

theorem p3ep_embed_injective {K : Type} [Neg K] {h k : Quat.H4 K}
    (he : p3epEmbed h = p3epEmbed k) : h = k :=
  Quat.h4_ext (congrArg Z8.a he) (congrArg Z8.l1 he) (congrArg Z8.l2 he) (congrArg Z8.l3 he)

def p3epQuatZ (h : QStar × TT) : Z4 := ofZ8 (p3epEmbed (Quat.toH h))

theorem p3ep_quat_zorn_mul (h k : QStar × TT) :
    zmul (p3epQuatZ h) (p3epQuatZ k) = p3epQuatZ (Quat.qmul (-𝟙) h k) := by
  apply Z4_ext
  unfold p3epQuatZ
  simp only [toZ8_zmul, toZ8_ofZ8, Quat.toH_qmul, neg_neg]
  exact p3ep_embed_mul _ _

theorem p3ep_quat_zorn_norm (h : QStar × TT) : normZ (p3epQuatZ h) = Quat.qnorm h := by
  rw [normZ_coord, p3epQuatZ, toZ8_ofZ8, p3ep_embed_norm, Quat.qnorm_normH]

theorem p3ep_quat_zorn_injective {h k : QStar × TT} (he : p3epQuatZ h = p3epQuatZ k) : h = k := by
  have hz := congrArg toZ8 he
  unfold p3epQuatZ at hz
  simp only [toZ8_ofZ8] at hz
  exact Quat.toH_injective (p3ep_embed_injective hz)

def p3epDouble {K : Type} [Add K] [Neg K] (h k : Quat.H4 K) : Z8 K :=
  ⟨h.a + k.a, -h.x1 + k.x1, -h.x2 + k.x2, -h.x3 + k.x3,
    h.x1 + k.x1, h.x2 + k.x2, h.x3 + k.x3, h.a + -k.a⟩

private theorem p3ep_cert_double_norm :
    polyCheck (normG (p3epDouble Quat.sQ Quat.sR))
      (Quat.normH Quat.sQ + -Quat.normH Quat.sR) = true := by decide +kernel

theorem p3ep_double_norm {K : Type} [CRing K] (h k : Quat.H4 K) :
    normG (p3epDouble h k) = Quat.normH h + -Quat.normH k :=
  polyCheck_sound (lookup (Quat.toLH h ++ Quat.toLH k)) p3ep_cert_double_norm

private def hC : Quat.H4 PE := Quat.symH i8
private def hD : Quat.H4 PE := Quat.symH i12

private theorem p3ep_cert_double_mul :
    checkZ (zmulG (p3epDouble Quat.sQ Quat.sR) (p3epDouble hC hD))
      (p3epDouble
        (Quat.addH (Quat.hmulS PE.one Quat.sQ hC) (Quat.hmulS PE.one (Quat.conjH hD) Quat.sR))
        (Quat.addH (Quat.hmulS PE.one hD Quat.sQ) (Quat.hmulS PE.one Quat.sR (Quat.conjH hC)))) = true := by
  decide +kernel

theorem p3ep_double_mul {K : Type} [CRing K] (h k u v : Quat.H4 K) :
    zmulG (p3epDouble h k) (p3epDouble u v) =
      p3epDouble
        (Quat.addH (Quat.hmulS 𝟙 h u) (Quat.hmulS 𝟙 (Quat.conjH v) k))
        (Quat.addH (Quat.hmulS 𝟙 v h) (Quat.hmulS 𝟙 k (Quat.conjH u))) :=
  eqZ_of_check (lookup (Quat.toLH h ++ (Quat.toLH k ++ (Quat.toLH u ++ Quat.toLH v)))) p3ep_cert_double_mul

end LocalStar.Zorn

#print axioms LocalStar.Zorn.p3ep_embed_mul
#print axioms LocalStar.Zorn.p3ep_embed_norm
#print axioms LocalStar.Zorn.p3ep_embed_injective
#print axioms LocalStar.Zorn.p3ep_quat_zorn_mul
#print axioms LocalStar.Zorn.p3ep_quat_zorn_norm
#print axioms LocalStar.Zorn.p3ep_quat_zorn_injective
#print axioms LocalStar.Zorn.p3ep_double_norm
#print axioms LocalStar.Zorn.p3ep_double_mul
