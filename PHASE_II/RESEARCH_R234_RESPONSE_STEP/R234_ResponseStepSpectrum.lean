import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R225_P55_SPECTRAL_IDEMPOTENTS.R225_P55SpectralCoordinates
import RESEARCH_R226_P55_SPECTRAL_PROJECTORS.R226_P55SpectralProjectorLaws
import RESEARCH_R231_GLOBAL_COMPLEX_SPECTRUM.R231_GlobalComplexSpectrum
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

def r234Tdiag (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) : R180ComplexVector o :=
  (r234T o X.1,r234T o X.2)

def r234RotateCoords (c : R225P55Coords) : R225P55Coords :=
  ((r234Cos*c.1.1 + -(r234Sin*c.1.2),r234Sin*c.1.1+r234Cos*c.1.2),
   (r234Cos*c.2.1 + -(r234Sin*c.2.2),r234Sin*c.2.1+r234Cos*c.2.2))

theorem r234_Tdiag_lift (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r234Tdiag o (r225P55Lift o c) = r225P55Lift o (r234RotateCoords c) :=
  Prod.ext (r234_T_plane o c.1.1 c.1.2) (r234_T_plane o c.2.1 c.2.2)

theorem r234_rotate_plus (c : R225P55Coords) (h : r225Jcoords c = r225Icoords c) :
    r234RotateCoords c = r226ScalarCoords (r234Cos,r234Sin) c := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  have hs : s = y := congrArg (fun z : R225P55Coords => z.2.2) h
  have ht : t = -x := by
    have he := congrArg (fun z : R225P55Coords => -z.2.1) h
    change -(-t) = -x at he
    rw [neg_neg] at he
    exact he
  subst hs
  subst ht
  simp only [r234RotateCoords,r226ScalarCoords,neg_mul,mul_neg,neg_neg,add_comm]

theorem r234_rotate_minus (c : R225P55Coords) (h : r225Jcoords c = r225MinusIcoords c) :
    r234RotateCoords c = r226ScalarCoords (r234Cos,-r234Sin) c := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  have hx : x = t := congrArg (fun z : R225P55Coords => z.1.2) h
  have hs : s = -y := congrArg (fun z : R225P55Coords => z.2.2) h
  subst hx
  subst hs
  simp only [r234RotateCoords,r226ScalarCoords,neg_mul,mul_neg,neg_neg,add_comm]

theorem r234_Tdiag_plus (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r234Tdiag o (r231Ep o X) = Run2B05.externalScalar o (r234Cos,r234Sin) (r231Ep o X) := by
  unfold r231Ep
  rw [r234_Tdiag_lift,r226_P55_scalar]
  exact congrArg (r225P55Lift o) (r234_rotate_plus _ (r226_plus_image_eigen (r231Coords o X)))

theorem r234_Tdiag_minus (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r234Tdiag o (r231Em o X) = Run2B05.externalScalar o (r234Cos,-r234Sin) (r231Em o X) := by
  unfold r231Em
  rw [r234_Tdiag_lift,r226_P55_scalar]
  exact congrArg (r225P55Lift o) (r234_rotate_minus _ (r226_minus_image_eigen (r231Coords o X)))

def r234Eone (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) : R180ComplexVector o :=
  (r234KernelPlus o (r231Residual o X.1),r234KernelPlus o (r231Residual o X.2))

def r234EminusOne (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) : R180ComplexVector o :=
  (r234KernelMinus o (r231Residual o X.1),r234KernelMinus o (r231Residual o X.2))

theorem r234_Eone_kernel (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r225P55Jdiag o (r234Eone o X) = r231Zero o :=
  Prod.ext (r234_plus_kernel o _ (r231_residual_J_zero o X.1)) (r234_plus_kernel o _ (r231_residual_J_zero o X.2))

theorem r234_EminusOne_kernel (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r225P55Jdiag o (r234EminusOne o X) = r231Zero o :=
  Prod.ext (r234_minus_kernel o _ (r231_residual_J_zero o X.1)) (r234_minus_kernel o _ (r231_residual_J_zero o X.2))

theorem r234_Eone_idem (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r234Eone o (r234Eone o X) = r234Eone o X := by
  have h := (r231_E0_fixed_iff o (r234Eone o X)).mpr (r234_Eone_kernel o X)
  apply Prod.ext
  · change r234KernelPlus o (r231Residual o (r234KernelPlus o (r231Residual o X.1))) = r234KernelPlus o (r231Residual o X.1)
    refine (congrArg (r234KernelPlus o) (congrArg Prod.fst h)).trans ?_
    exact r234_kernel_plus_idem o _ (r231_residual_J_zero o X.1)
  · change r234KernelPlus o (r231Residual o (r234KernelPlus o (r231Residual o X.2))) = r234KernelPlus o (r231Residual o X.2)
    refine (congrArg (r234KernelPlus o) (congrArg Prod.snd h)).trans ?_
    exact r234_kernel_plus_idem o _ (r231_residual_J_zero o X.2)

theorem r234_EminusOne_idem (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r234EminusOne o (r234EminusOne o X) = r234EminusOne o X := by
  have h := (r231_E0_fixed_iff o (r234EminusOne o X)).mpr (r234_EminusOne_kernel o X)
  apply Prod.ext
  · change r234KernelMinus o (r231Residual o (r234KernelMinus o (r231Residual o X.1))) = r234KernelMinus o (r231Residual o X.1)
    refine (congrArg (r234KernelMinus o) (congrArg Prod.fst h)).trans ?_
    exact r234_kernel_minus_idem o _ (r231_residual_J_zero o X.1)
  · change r234KernelMinus o (r231Residual o (r234KernelMinus o (r231Residual o X.2))) = r234KernelMinus o (r231Residual o X.2)
    refine (congrArg (r234KernelMinus o) (congrArg Prod.snd h)).trans ?_
    exact r234_kernel_minus_idem o _ (r231_residual_J_zero o X.2)

theorem r234_endpoints_sum (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r226AddLifted o (r234Eone o X) (r234EminusOne o X) = r231E0 o X :=
  Prod.ext (r234_kernel_parts_sum o (r231Residual o X.1)) (r234_kernel_parts_sum o (r231Residual o X.2))

theorem r234_four_resolution (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r226AddLifted o (r226AddLifted o (r234Eone o X) (r234EminusOne o X))
      (r226AddLifted o (r231Ep o X) (r231Em o X)) = X := by
  rw [r234_endpoints_sum]
  exact r231_resolution_identity o X

theorem r234_scalar_one (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    Run2B05.externalScalar o (𝟙,𝟘) X = X := by
  apply Prod.ext
  · change r169Frame o X.1 X.2 𝟙 (-𝟘) = X.1
    rw [neg_zero]
    exact r169Frame_first o _ _
  · exact r169Frame_second o _ _

theorem r234_scalar_minus_one (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    Run2B05.externalScalar o (-𝟙,𝟘) X = (omegaHaarCompletion_neg o X.1,omegaHaarCompletion_neg o X.2) := by
  apply Prod.ext
  · change r169Frame o X.1 X.2 (-𝟙) (-𝟘) = omegaHaarCompletion_neg o X.1
    apply omegaHaarCompletion_pair_ext o
    intro C
    rw [r169Frame_pair_right,omegaHaarCompletion_pair_neg_right,neg_zero,zero_mul,add_zero,neg_mul,one_mul]
  · change r169Frame o X.1 X.2 𝟘 (-𝟙) = omegaHaarCompletion_neg o X.2
    apply omegaHaarCompletion_pair_ext o
    intro C
    rw [r169Frame_pair_right,omegaHaarCompletion_pair_neg_right,zero_mul,zero_add,neg_mul,one_mul]

theorem r234_Tdiag_one (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r234Tdiag o (r234Eone o X) = Run2B05.externalScalar o (𝟙,𝟘) (r234Eone o X) :=
  (Prod.ext (r234_kernel_plus_eigen o _ (r231_residual_J_zero o X.1))
    (r234_kernel_plus_eigen o _ (r231_residual_J_zero o X.2))).trans (r234_scalar_one o _).symm

theorem r234_Tdiag_minus_one (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r234Tdiag o (r234EminusOne o X) = Run2B05.externalScalar o (-𝟙,𝟘) (r234EminusOne o X) :=
  (Prod.ext (r234_kernel_minus_eigen o _ (r231_residual_J_zero o X.1))
    (r234_kernel_minus_eigen o _ (r231_residual_J_zero o X.2))).trans (r234_scalar_minus_one o _).symm

theorem r234_T_residual_selfAdjoint (o : OmegaNode TreeN.zero) (X Y : R174Vector o) :
    omegaHaarCompletion_pair o (r234T o (r231Residual o X)) Y = omegaHaarCompletion_pair o X (r234T o (r231Residual o Y)) := by
  have hX := r231_residual_fixed_of_kernel o _ (r234_T_kernel o _ (r231_residual_J_zero o X))
  have hY := r231_residual_fixed_of_kernel o _ (r234_T_kernel o _ (r231_residual_J_zero o Y))
  calc
    _ = omegaHaarCompletion_pair o (r231Residual o (r234T o (r231Residual o X))) Y :=
      congrArg (fun U => omegaHaarCompletion_pair o U Y) hX.symm
    _ = omegaHaarCompletion_pair o (r234T o (r231Residual o X)) (r231Residual o Y) := r231_residual_selfAdjoint o _ _
    _ = omegaHaarCompletion_pair o (r231Residual o X) (r234Reverse o (r231Residual o Y)) :=
      omegaHaarCompletion_responseStep_reverseAdjoint o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) _ _
    _ = omegaHaarCompletion_pair o (r231Residual o X) (r234T o (r231Residual o Y)) :=
      congrArg (omegaHaarCompletion_pair o (r231Residual o X)) (r234_reverse_kernel o _ (r231_residual_J_zero o Y)).symm
    _ = omegaHaarCompletion_pair o X (r231Residual o (r234T o (r231Residual o Y))) := r231_residual_selfAdjoint o _ _
    _ = _ := congrArg (omegaHaarCompletion_pair o X) hY

theorem r234_real_one_selfAdjoint (o : OmegaNode TreeN.zero) : R165SelfAdjoint o (fun X => r234KernelPlus o (r231Residual o X)) := by
  intro X Y
  unfold r234KernelPlus
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right,r231_residual_selfAdjoint o X Y,r234_T_residual_selfAdjoint]

theorem r234_real_minus_one_selfAdjoint (o : OmegaNode TreeN.zero) : R165SelfAdjoint o (fun X => r234KernelMinus o (r231Residual o X)) := by
  intro X Y
  unfold r234KernelMinus
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_right,r231_residual_selfAdjoint o X Y,r234_T_residual_selfAdjoint]

theorem r234_Eone_selfAdjoint (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r234Eone o X) Y = Run2B05.externalHermitian o X (r234Eone o Y) := by
  rw [Run2B05.externalHermitian_coordinates,Run2B05.externalHermitian_coordinates]
  apply Prod.ext
  · change omegaHaarCompletion_pair o (r234KernelPlus o (r231Residual o X.1)) Y.1 +
      omegaHaarCompletion_pair o (r234KernelPlus o (r231Residual o X.2)) Y.2 =
      omegaHaarCompletion_pair o X.1 (r234KernelPlus o (r231Residual o Y.1)) +
      omegaHaarCompletion_pair o X.2 (r234KernelPlus o (r231Residual o Y.2))
    rw [r234_real_one_selfAdjoint o X.1 Y.1,r234_real_one_selfAdjoint o X.2 Y.2]
  · change omegaHaarCompletion_pair o (r234KernelPlus o (r231Residual o X.1)) Y.2 +
      -omegaHaarCompletion_pair o (r234KernelPlus o (r231Residual o X.2)) Y.1 =
      omegaHaarCompletion_pair o X.1 (r234KernelPlus o (r231Residual o Y.2)) +
      -omegaHaarCompletion_pair o X.2 (r234KernelPlus o (r231Residual o Y.1))
    rw [r234_real_one_selfAdjoint o X.1 Y.2,r234_real_one_selfAdjoint o X.2 Y.1]

theorem r234_EminusOne_selfAdjoint (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r234EminusOne o X) Y = Run2B05.externalHermitian o X (r234EminusOne o Y) := by
  rw [Run2B05.externalHermitian_coordinates,Run2B05.externalHermitian_coordinates]
  apply Prod.ext
  · change omegaHaarCompletion_pair o (r234KernelMinus o (r231Residual o X.1)) Y.1 +
      omegaHaarCompletion_pair o (r234KernelMinus o (r231Residual o X.2)) Y.2 =
      omegaHaarCompletion_pair o X.1 (r234KernelMinus o (r231Residual o Y.1)) +
      omegaHaarCompletion_pair o X.2 (r234KernelMinus o (r231Residual o Y.2))
    rw [r234_real_minus_one_selfAdjoint o X.1 Y.1,r234_real_minus_one_selfAdjoint o X.2 Y.2]
  · change omegaHaarCompletion_pair o (r234KernelMinus o (r231Residual o X.1)) Y.2 +
      -omegaHaarCompletion_pair o (r234KernelMinus o (r231Residual o X.2)) Y.1 =
      omegaHaarCompletion_pair o X.1 (r234KernelMinus o (r231Residual o Y.2)) +
      -omegaHaarCompletion_pair o X.2 (r234KernelMinus o (r231Residual o Y.1))
    rw [r234_real_minus_one_selfAdjoint o X.1 Y.2,r234_real_minus_one_selfAdjoint o X.2 Y.1]

theorem r234_endpoints_orthogonal (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r234Eone o X) (r234EminusOne o Y) = (𝟘,𝟘) := by
  simp only [Run2B05.externalHermitian_coordinates,r234Eone,r234EminusOne,
    r234_kernel_parts_orthogonal o _ _ (r231_residual_J_zero o X.1) (r231_residual_J_zero o Y.1),
    r234_kernel_parts_orthogonal o _ _ (r231_residual_J_zero o X.2) (r231_residual_J_zero o Y.2),
    r234_kernel_parts_orthogonal o _ _ (r231_residual_J_zero o X.1) (r231_residual_J_zero o Y.2),
    r234_kernel_parts_orthogonal o _ _ (r231_residual_J_zero o X.2) (r231_residual_J_zero o Y.1),neg_zero,zero_add]

theorem r234_one_Ep_orthogonal (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r234Eone o X) (r231Ep o Y) = (𝟘,𝟘) :=
  (congrArg (fun U => Run2B05.externalHermitian o U (r231Ep o Y)) ((r231_E0_fixed_iff o _).mpr (r234_Eone_kernel o X)).symm).trans
    (r231_E0_Ep_orthogonal o (r234Eone o X) Y)

theorem r234_one_Em_orthogonal (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r234Eone o X) (r231Em o Y) = (𝟘,𝟘) :=
  (congrArg (fun U => Run2B05.externalHermitian o U (r231Em o Y)) ((r231_E0_fixed_iff o _).mpr (r234_Eone_kernel o X)).symm).trans
    (r231_E0_Em_orthogonal o (r234Eone o X) Y)

theorem r234_minus_one_Ep_orthogonal (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r234EminusOne o X) (r231Ep o Y) = (𝟘,𝟘) :=
  (congrArg (fun U => Run2B05.externalHermitian o U (r231Ep o Y)) ((r231_E0_fixed_iff o _).mpr (r234_EminusOne_kernel o X)).symm).trans
    (r231_E0_Ep_orthogonal o (r234EminusOne o X) Y)

theorem r234_minus_one_Em_orthogonal (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r234EminusOne o X) (r231Em o Y) = (𝟘,𝟘) :=
  (congrArg (fun U => Run2B05.externalHermitian o U (r231Em o Y)) ((r231_E0_fixed_iff o _).mpr (r234_EminusOne_kernel o X)).symm).trans
    (r231_E0_Em_orthogonal o (r234EminusOne o X) Y)

theorem r234_Tdiag_add (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    r234Tdiag o (r226AddLifted o X Y) = r226AddLifted o (r234Tdiag o X) (r234Tdiag o Y) :=
  Prod.ext (r234_T_add o X.1 Y.1) (r234_T_add o X.2 Y.2)

theorem r234_T_frame (o : OmegaNode TreeN.zero) (U V : R174Vector o) (x y : TreeR QStar) :
    r234T o (r169Frame o U V x y) = r169Frame o (r234T o U) (r234T o V) x y := by
  unfold r169Frame
  rw [r234_T_add,r234_T_scale,r234_T_scale]

theorem r234_Tdiag_scalar (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (X : R180ComplexVector o) :
    r234Tdiag o (Run2B05.externalScalar o q X) = Run2B05.externalScalar o q (r234Tdiag o X) :=
  Prod.ext (r234_T_frame o X.1 X.2 q.1 (-q.2)) (r234_T_frame o X.1 X.2 q.2 q.1)

theorem r234_Tdiag_hermitian (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r234Tdiag o X) (r234Tdiag o Y) = Run2B05.externalHermitian o X Y := by
  simp only [Run2B05.externalHermitian_coordinates,r234Tdiag,r234T,omegaHaarCompletion_responseStep_pair]

theorem r234_Tdiag_reconstruct (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r234Tdiag o X = r226AddLifted o
      (r226AddLifted o (Run2B05.externalScalar o (𝟙,𝟘) (r234Eone o X))
        (Run2B05.externalScalar o (-𝟙,𝟘) (r234EminusOne o X)))
      (r226AddLifted o (Run2B05.externalScalar o (r234Cos,r234Sin) (r231Ep o X))
        (Run2B05.externalScalar o (r234Cos,-r234Sin) (r231Em o X))) := by
  have h := congrArg (r234Tdiag o) (r234_four_resolution o X)
  change r234Tdiag o (r226AddLifted o (r226AddLifted o (r234Eone o X) (r234EminusOne o X))
    (r226AddLifted o (r231Ep o X) (r231Em o X))) = r234Tdiag o X at h
  rw [r234_Tdiag_add,r234_Tdiag_add,r234_Tdiag_add,r234_Tdiag_one,r234_Tdiag_minus_one,r234_Tdiag_plus,r234_Tdiag_minus] at h
  exact h.symm

theorem r234_Tdiag_one_exists (o : OmegaNode TreeN.zero) :
    ∃ X : R180ComplexVector o, X ≠ r231Zero o ∧ r234Tdiag o X = Run2B05.externalScalar o (𝟙,𝟘) X := by
  let X : R180ComplexVector o := (r227BranchVector o TreeN.zero,omegaHaarCompletion_zero o)
  refine ⟨X,?_,?_⟩
  · intro h
    exact r227_branch_nonzero o TreeN.zero (congrArg Prod.fst h)
  · have e : r234Tdiag o X = X := Prod.ext (r234_T_plus_witness o) (r234_T_zero o)
    exact e.trans (r234_scalar_one o X).symm

theorem r234_Tdiag_minus_one_exists (o : OmegaNode TreeN.zero) :
    ∃ X : R180ComplexVector o, X ≠ r231Zero o ∧ r234Tdiag o X = Run2B05.externalScalar o (-𝟙,𝟘) X := by
  let X : R180ComplexVector o := (r227BranchVector o TreeN.one,omegaHaarCompletion_zero o)
  refine ⟨X,?_,?_⟩
  · intro h
    exact r227_branch_nonzero o TreeN.one (congrArg Prod.fst h)
  · refine (Prod.ext (r234_T_minus_witness o) ?_).trans (r234_scalar_minus_one o X).symm
    refine (r234_T_zero o).trans ?_
    apply omegaHaarCompletion_pair_ext o
    intro C
    rw [omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]

theorem r234_Tdiag_plus_exists (o : OmegaNode TreeN.zero) :
    ∃ X : R180ComplexVector o, X ≠ r231Zero o ∧ r234Tdiag o X = Run2B05.externalScalar o (r234Cos,r234Sin) X :=
  ⟨r231Ep o (r225P55Lift o r225EplusCoords),r231_Ep_witness_nonzero o,r234_Tdiag_plus o _⟩

theorem r234_Tdiag_minus_exists (o : OmegaNode TreeN.zero) :
    ∃ X : R180ComplexVector o, X ≠ r231Zero o ∧ r234Tdiag o X = Run2B05.externalScalar o (r234Cos,-r234Sin) X :=
  ⟨r231Em o (r225P55Lift o r225EminusCoords),r231_Em_witness_nonzero o,r234_Tdiag_minus o _⟩

end LocalStar.Rootless
