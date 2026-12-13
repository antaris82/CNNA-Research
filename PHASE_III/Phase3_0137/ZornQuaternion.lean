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

-- CL-26 (claim 193eae90d7744e02b733326a7b4f62d6): accepted candidate DoubleInverse.lean, body verbatim.
open CSR CRing TField

namespace LocalStar.Zorn

variable {K : Type} [TField K]

private def half (x : K) : K := inv (𝟙 + 𝟙) * x

private theorem half_add (x y : K) : half (x + y) = half x + half y :=
  left_distrib _ _ _

private theorem half_neg (x : K) : half (-x) = -half x :=
  mul_neg _ _

private theorem half_twice (x : K) : half (x + x) = x := by
  have ht := natCast_succ_ne_zero (K := K) TreeN.one
  change 𝟙 + (𝟙 + 𝟘 : K) ≠ 𝟘 at ht
  rw [add_zero] at ht
  rw [half, ← LocalStar.two_mul' x, ← mul_assoc, inv_mul_cancel' ht, one_mul]

private theorem half_pair (x y : K) : half ((x + y) + (x + -y)) = x := by
  rw [add_add_add_comm, add_neg_cancel, add_zero, half_twice]

private theorem half_pair' (x y : K) : half ((x + y) + -(x + -y)) = y := by
  rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, half_twice]

private theorem pair_half (x y : K) : half (x + y) + half (x + -y) = x := by
  rw [← half_add, half_pair]

private theorem pair_half' (x y : K) : half (x + y) + -half (x + -y) = y := by
  rw [← half_neg, ← half_add, half_pair']

def p3epUndouble (z : Z8 K) : Quat.H4 K × Quat.H4 K :=
  (⟨half (z.a + z.d), half (z.l1 + -z.x1), half (z.l2 + -z.x2), half (z.l3 + -z.x3)⟩,
   ⟨half (z.a + -z.d), half (z.l1 + z.x1), half (z.l2 + z.x2), half (z.l3 + z.x3)⟩)

theorem p3ep_undouble_double (h k : Quat.H4 K) :
    p3epUndouble (p3epDouble h k) = (h, k) := by
  apply Prod.ext
  · apply Quat.h4_ext
    · exact half_pair h.a k.a
    · simpa only [p3epUndouble, p3epDouble, add_comm (-h.x1) k.x1, add_comm h.x1 k.x1] using half_pair' k.x1 h.x1
    · simpa only [p3epUndouble, p3epDouble, add_comm (-h.x2) k.x2, add_comm h.x2 k.x2] using half_pair' k.x2 h.x2
    · simpa only [p3epUndouble, p3epDouble, add_comm (-h.x3) k.x3, add_comm h.x3 k.x3] using half_pair' k.x3 h.x3
  · apply Quat.h4_ext
    · exact half_pair' h.a k.a
    · simpa only [p3epUndouble, p3epDouble, add_comm (-h.x1) k.x1, add_comm h.x1 k.x1] using half_pair k.x1 h.x1
    · simpa only [p3epUndouble, p3epDouble, add_comm (-h.x2) k.x2, add_comm h.x2 k.x2] using half_pair k.x2 h.x2
    · simpa only [p3epUndouble, p3epDouble, add_comm (-h.x3) k.x3, add_comm h.x3 k.x3] using half_pair k.x3 h.x3

theorem p3ep_double_undouble (z : Z8 K) :
    p3epDouble (p3epUndouble z).1 (p3epUndouble z).2 = z := by
  apply z8_ext
  · exact pair_half z.a z.d
  · exact (add_comm _ _).trans (pair_half' z.l1 z.x1)
  · exact (add_comm _ _).trans (pair_half' z.l2 z.x2)
  · exact (add_comm _ _).trans (pair_half' z.l3 z.x3)
  · exact (add_comm _ _).trans (pair_half z.l1 z.x1)
  · exact (add_comm _ _).trans (pair_half z.l2 z.x2)
  · exact (add_comm _ _).trans (pair_half z.l3 z.x3)
  · exact pair_half' z.a z.d

theorem p3ep_undouble_add (z w : Z8 K) :
    p3epUndouble (addG z w) =
      (Quat.addH (p3epUndouble z).1 (p3epUndouble w).1,
       Quat.addH (p3epUndouble z).2 (p3epUndouble w).2) := by
  apply Prod.ext <;> apply Quat.h4_ext <;>
    simp only [p3epUndouble, addG, Quat.addH, neg_add, add_add_add_comm, half_add]

private theorem half_smul (c x : K) : half (c * x) = c * half x := by
  unfold half
  rw [← mul_assoc, mul_comm (inv (𝟙 + 𝟙)) c, mul_assoc]

theorem p3ep_undouble_smul (c : K) (z : Z8 K) :
    p3epUndouble (smulG c z) =
      (Quat.smulH c (p3epUndouble z).1, Quat.smulH c (p3epUndouble z).2) := by
  apply Prod.ext <;> apply Quat.h4_ext <;>
    simp only [p3epUndouble, smulG, Quat.smulH, ← mul_neg, ← left_distrib, half_smul]

theorem p3ep_undouble_norm (z : Z8 K) :
    normG z = Quat.normH (p3epUndouble z).1 + -Quat.normH (p3epUndouble z).2 := by
  exact (congrArg normG (p3ep_double_undouble z).symm).trans (p3ep_double_norm _ _)

theorem p3ep_undouble_mul (z w : Z8 K) :
    p3epUndouble (zmulG z w) =
      (Quat.addH (Quat.hmulS 𝟙 (p3epUndouble z).1 (p3epUndouble w).1)
        (Quat.hmulS 𝟙 (Quat.conjH (p3epUndouble w).2) (p3epUndouble z).2),
       Quat.addH (Quat.hmulS 𝟙 (p3epUndouble w).2 (p3epUndouble z).1)
        (Quat.hmulS 𝟙 (p3epUndouble z).2 (Quat.conjH (p3epUndouble w).1))) := by
  have e : zmulG z w =
      zmulG (p3epDouble (p3epUndouble z).1 (p3epUndouble z).2)
        (p3epDouble (p3epUndouble w).1 (p3epUndouble w).2) := by
    rw [p3ep_double_undouble, p3ep_double_undouble]
  rw [e, p3ep_double_mul, p3ep_undouble_double]

end LocalStar.Zorn
