import Finite_Sign.S1BirthWedge

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

def birthOp (A B : Child b → Bool) : COp b :=
  comp (comm (respR B) (respR A))

theorem birthOp_eq_wedge {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) :
    birthOp A B = cwedge (ind1 (single n)) (ind1 A) := by
  funext i j
  exact birth_comm_child H i j

theorem birthOp_range {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) (x : CV b) (i : Child b) :
    cact (birthOp A B) x i =
      ChildModule.dot (ind1 A) x * ind1 (single n) i +
        -(ChildModule.dot (ind1 (single n)) x) * ind1 A i := by
  rw [birthOp_eq_wedge H]
  exact cwedge_range_plane (ind1 (single n)) (ind1 A) x i

theorem birthOp_annihilates_orthogonal {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) (x : CV b)
    (hnew : ChildModule.dot (ind1 (single n)) x = 𝟘)
    (hold : ChildModule.dot (ind1 A) x = 𝟘) (i : Child b) :
    cact (birthOp A B) x i = 𝟘 := by
  rw [birthOp_range H x i]
  simp only [hold, hnew, zero_mul, neg_zero, add_zero]

theorem cwedge_cube (p q x : CV b) (i : Child b) :
    cact (cwedge p q) (cact (cwedge p q) (cact (cwedge p q) x)) i =
      -gramDet p q * cact (cwedge p q) x i := by
  have hrange : cact (cwedge p q) x =
      (fun j => ChildModule.dot q x * p j +
        -(ChildModule.dot p x) * q j) := by
    funext j
    exact cwedge_range_plane p q x j
  simpa only [hrange] using
    (cwedge_sq_plane p q (ChildModule.dot q x) (-(ChildModule.dot p x)) i)

theorem birthOp_cube {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) (x : CV b) (i : Child b) :
    cact (birthOp A B) (cact (birthOp A B) (cact (birthOp A B) x)) i =
      -(card (K := QStar) b A) * cact (birthOp A B) x i := by
  rw [birthOp_eq_wedge H]
  rw [← birth_gram_det A n H.new_absent]
  exact cwedge_cube (ind1 (single n)) (ind1 A) x i

theorem birthOp_orientation {A B : Child b → Bool} {n old : Child b}
    (H : BirthData A B n) (hOld : A old = true) :
    birthOp A B n old = 𝟙 := by
  rw [birthOp_eq_wedge H]
  change ind (single n n) * ind (A old) +
    -(ind (A n) * ind (single n old)) = 𝟙
  rw [single_self, hOld, H.new_absent]
  change (𝟙 : QStar) * 𝟙 + -(𝟘 * ind (single n old)) = 𝟙
  rw [one_mul, zero_mul, neg_zero, add_zero]

theorem birthOp_nonzero {A B : Child b → Bool} {n old : Child b}
    (H : BirthData A B n) (hOld : A old = true) :
    ¬ ∀ i j, birthOp A B i j = 𝟘 := by
  intro hz
  have h : (𝟙 : QStar) = 𝟘 :=
    (birthOp_orientation H hOld).symm.trans (hz n old)
  exact one_ne_zero' h

theorem birthOp_skew {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) : IsSkewC (birthOp A B) :=
  birth_comm_skew H

end LocalStar

