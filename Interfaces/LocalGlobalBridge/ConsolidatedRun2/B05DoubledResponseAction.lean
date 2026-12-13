import Rootless_Global.G565HaarResponseIteration
import Rootless_Global.G681HaarExternalPhaseInverse
import Rootless_Global.G680HaarBinaryMixtureRadical
import Rootless_Global.G716HaarResponseHistories

open CSR CRing

namespace LocalStar.Rootless.Run2B05

open PolyId Zorn

def externalHermitian (p : OmegaNode TreeN.zero) (U V : R180ComplexVector p) : r173RotationCoord :=
  r179ExternalComplexPair p (U.1, omegaHaarCompletion_neg p U.2) V

theorem externalHermitian_coordinates (p : OmegaNode TreeN.zero) (U V : R180ComplexVector p) :
    externalHermitian p U V =
      (omegaHaarCompletion_pair p U.1 V.1 + omegaHaarCompletion_pair p U.2 V.2,
       omegaHaarCompletion_pair p U.1 V.2 + -omegaHaarCompletion_pair p U.2 V.1) := by
  unfold externalHermitian r179ExternalComplexPair
  simp only [omegaHaarCompletion_pair_neg_left, neg_neg]

theorem externalHermitian_self_imag (p : OmegaNode TreeN.zero) (U : R180ComplexVector p) :
    (externalHermitian p U U).2 = 𝟘 := by
  rw [externalHermitian_coordinates, omegaHaarCompletion_pair_comm p U.2 U.1, add_neg_cancel]

theorem externalHermitian_self_real (p : OmegaNode TreeN.zero) (U : R180ComplexVector p) :
    𝟘 ≤ (externalHermitian p U U).1 ∧
      ((externalHermitian p U U).1 = 𝟘 ↔ U = (omegaHaarCompletion_zero p, omegaHaarCompletion_zero p)) := by
  rw [externalHermitian_coordinates]
  have hx := omegaHaarCompletion_pair_nonneg p U.1
  have hy := omegaHaarCompletion_pair_nonneg p U.2
  constructor
  · have h := TreeR.add_le_add hx hy
    rw [zero_add] at h
    exact h
  · constructor
    · intro h
      obtain ⟨hz, hw⟩ := r180Nonneg_sum_zero _ _ ((TreeR.nonneg_iff _).1 hx) ((TreeR.nonneg_iff _).1 hy) h
      exact Prod.ext ((omegaHaarCompletion_pair_definite p U.1).mp hz)
        ((omegaHaarCompletion_pair_definite p U.2).mp hw)
    · intro h
      rw [h]
      simp only [omegaHaarCompletion_pair_zero_left, zero_add]

def externalScalar (p : OmegaNode TreeN.zero) (q : r173RotationCoord) (U : R180ComplexVector p) : R180ComplexVector p :=
  (r169Frame p U.1 U.2 q.1 (-q.2), r169Frame p U.1 U.2 q.2 q.1)

theorem externalHermitian_symmetry (p : OmegaNode TreeN.zero) (U V : R180ComplexVector p) :
    externalHermitian p V U = r173RotationInv (externalHermitian p U V) := by
  simp only [externalHermitian_coordinates, r173RotationInv]
  apply Prod.ext
  · change omegaHaarCompletion_pair p V.1 U.1 + omegaHaarCompletion_pair p V.2 U.2 = _
    rw [omegaHaarCompletion_pair_comm p V.1 U.1, omegaHaarCompletion_pair_comm p V.2 U.2]
  · change omegaHaarCompletion_pair p V.1 U.2 + -omegaHaarCompletion_pair p V.2 U.1 =
      -(omegaHaarCompletion_pair p U.1 V.2 + -omegaHaarCompletion_pair p U.2 V.1)
    rw [omegaHaarCompletion_pair_comm p V.1 U.2, omegaHaarCompletion_pair_comm p V.2 U.1, neg_add, neg_neg, add_comm (omegaHaarCompletion_pair p U.2 V.1)]

private theorem scalar_real_cert : polyCheck
    ((vv i0*vv i2+(-vv i1)*vv i3)+(vv i1*vv i4+vv i0*vv i5))
    (vv i0*(vv i2+vv i5) + -(vv i1*(vv i3 + -vv i4))) = true := by decide +kernel

private theorem scalar_imag_cert : polyCheck
    ((vv i1*vv i2+vv i0*vv i3) + -(vv i0*vv i4+(-vv i1)*vv i5))
    (vv i1*(vv i2+vv i5) + vv i0*(vv i3 + -vv i4)) = true := by decide +kernel

theorem externalHermitian_scalar_right (p : OmegaNode TreeN.zero) (q : r173RotationCoord) (U V : R180ComplexVector p) :
    externalHermitian p U (externalScalar p q V) = r173RotationMul q (externalHermitian p U V) := by
  simp only [externalHermitian_coordinates, externalScalar, r169Frame_pair_right, r173RotationMul]
  let rho := lookup [q.1, q.2, omegaHaarCompletion_pair p U.1 V.1, omegaHaarCompletion_pair p U.1 V.2,
    omegaHaarCompletion_pair p U.2 V.1, omegaHaarCompletion_pair p U.2 V.2]
  exact Prod.ext (polyCheck_sound rho scalar_real_cert) (polyCheck_sound rho scalar_imag_cert)

def diagonalIterate (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN)
    (U : R180ComplexVector p) : R180ComplexVector p :=
  (omegaHaarCompletion_responseIterate p a d n U.1, omegaHaarCompletion_responseIterate p a d n U.2)

private theorem reflection_frame (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (U V : R174Vector p) (x y : TreeR QStar) :
    omegaHaarCompletion_reflection p a (r169Frame p U V x y) =
      r169Frame p (omegaHaarCompletion_reflection p a U) (omegaHaarCompletion_reflection p a V) x y := by
  calc
    _ = r181ResponseEval p (r186ReflectionExpr a) (r169Frame p U V x y) := (r186ReflectionExpr_eval p a _).symm
    _ = r169Frame p (r181ResponseEval p (r186ReflectionExpr a) U) (r181ResponseEval p (r186ReflectionExpr a) V) x y := by
      unfold r169Frame
      simp only [r181ResponseEval_add, r181ResponseEval_scale]
    _ = _ := by simp only [r186ReflectionExpr_eval]

theorem iterate_frame (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN)
    (U V : R174Vector p) (x y : TreeR QStar) :
    omegaHaarCompletion_responseIterate p a d n (r169Frame p U V x y) =
      r169Frame p (omegaHaarCompletion_responseIterate p a d n U) (omegaHaarCompletion_responseIterate p a d n V) x y := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseIterate p a d n (r169Frame p U V x y)) =
      r169Frame p (omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseIterate p a d n U))
        (omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseIterate p a d n V)) x y
    rw [ih]
    unfold omegaHaarCompletion_responseStep
    simp only [reflection_frame]

theorem diagonalIterate_scalar (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN)
    (q : r173RotationCoord) (U : R180ComplexVector p) :
    diagonalIterate p a d n (externalScalar p q U) = externalScalar p q (diagonalIterate p a d n U) := by
  unfold diagonalIterate externalScalar
  simp only [iterate_frame]

theorem diagonalIterate_preserves (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN)
    (U V : R180ComplexVector p) :
    externalHermitian p (diagonalIterate p a d n U) (diagonalIterate p a d n V) = externalHermitian p U V := by
  simp only [externalHermitian_coordinates, diagonalIterate, omegaHaarCompletion_responseIterate_pair]

theorem diagonalIterate_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : R180ComplexVector p) :
    diagonalIterate p a d TreeN.zero U = U := rfl

theorem diagonalIterate_add (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (m n : TreeN) (U : R180ComplexVector p) :
    diagonalIterate p a d (m+n) U = diagonalIterate p a d m (diagonalIterate p a d n U) := by
  unfold diagonalIterate
  simp only [omegaHaarCompletion_responseIterate_add]

theorem diagonalIterate_inverse (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) (U : R180ComplexVector p) :
    diagonalIterate p d a n (diagonalIterate p a d n U) = U := by
  unfold diagonalIterate
  simp only [omegaHaarCompletion_responseIterate_inverse]

theorem diagonalIterate_moves (p : OmegaNode TreeN.zero) :
    ∃ a d : OmegaHaarAnchorIndex, ∃ U : R180ComplexVector p, diagonalIterate p a d TreeN.one U ≠ U := by
  obtain ⟨a, d, A, ha, _⟩ := omegaHaarCompletion_has_nontrivial_responseStep p
  refine ⟨a, d, (A, omegaHaarCompletion_zero p), ?_⟩
  intro h
  exact ha (congrArg Prod.fst h)

#print axioms externalHermitian_self_imag
#print axioms externalHermitian_self_real
#print axioms externalHermitian_symmetry
#print axioms externalHermitian_scalar_right
#print axioms iterate_frame
#print axioms diagonalIterate_scalar
#print axioms diagonalIterate_preserves
#print axioms diagonalIterate_zero
#print axioms diagonalIterate_add
#print axioms diagonalIterate_inverse
#print axioms diagonalIterate_moves

end LocalStar.Rootless.Run2B05
