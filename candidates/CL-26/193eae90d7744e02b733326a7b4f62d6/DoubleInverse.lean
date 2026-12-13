import Phase3_0137.ZornQuaternion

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
