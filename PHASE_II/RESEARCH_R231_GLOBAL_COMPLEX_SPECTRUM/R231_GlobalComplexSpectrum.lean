import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R230_P55_COMMUTATOR.R230_RotationBridge
import RESEARCH_R230_P55_COMMUTATOR.R230C_KernelReduction
import RESEARCH_R225_P55_SPECTRAL_IDEMPOTENTS.R225_P55SpectralCoordinates
import RESEARCH_R226_P55_SPECTRAL_PROJECTORS.R226_P55SpectralProjectorLaws

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

abbrev r231Zero (o : OmegaNode TreeN.zero) : R180ComplexVector o :=
  (omegaHaarCompletion_zero o, omegaHaarCompletion_zero o)

def r231Coords (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) : R225P55Coords :=
  ((r229MiddleCoefficient o X.1, r230SecondCoefficient o X.1),
   (r229MiddleCoefficient o X.2, r230SecondCoefficient o X.2))

def r231S (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) : R180ComplexVector o :=
  (r230Support o X.1, r230Support o X.2)

def r231Residual (o : OmegaNode TreeN.zero) (X : R174Vector o) : R174Vector o :=
  omegaHaarCompletion_difference o X (r230Support o X)

def r231E0 (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) : R180ComplexVector o :=
  (r231Residual o X.1, r231Residual o X.2)

def r231Ep (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) : R180ComplexVector o :=
  r225P55Lift o (r225PplusCoords (r231Coords o X))

def r231Em (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) : R180ComplexVector o :=
  r225P55Lift o (r225PminusCoords (r231Coords o X))

theorem r231_support_lift (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231S o X = r225P55Lift o (r231Coords o X) := rfl

theorem r231_support_on_lift (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r231S o (r225P55Lift o c) = r225P55Lift o c :=
  Prod.ext (r230_support_on_plane o c.1.1 c.1.2) (r230_support_on_plane o c.2.1 c.2.2)

theorem r231_coords_lift (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r231Coords o (r225P55Lift o c) = c :=
  r225_P55_lift_injective o _ _
    ((r231_support_lift o (r225P55Lift o c)).symm.trans (r231_support_on_lift o c))

theorem r231_residual_selfAdjoint (o : OmegaNode TreeN.zero) :
    R165SelfAdjoint o (r231Residual o) := by
  intro X Y
  unfold r231Residual
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,r230_support_selfAdjoint]

theorem r231_residual_support_zero (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    r230Support o (r231Residual o X) = omegaHaarCompletion_zero o := by
  unfold r231Residual
  rw [r165SelfAdjoint_difference o _ (r230_support_selfAdjoint o),r230_support_idem]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem r231_residual_J_zero (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    r230J o (r231Residual o X) = omegaHaarCompletion_zero o :=
  (r230C_support_kernel_iff o _).mp (r231_residual_support_zero o X)

theorem r231_residual_fixed_of_kernel (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r231Residual o X = X := by
  unfold r231Residual
  rw [(r230C_support_kernel_iff o X).mpr h]
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem r231_E0_fixed_iff (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231E0 o X = X ↔ r225P55Jdiag o X = r231Zero o := by
  constructor
  · intro h
    refine Prod.ext ?_ ?_
    · exact (congrArg (r230J o) (congrArg Prod.fst h)).symm.trans (r231_residual_J_zero o X.1)
    · exact (congrArg (r230J o) (congrArg Prod.snd h)).symm.trans (r231_residual_J_zero o X.2)
  · intro h
    exact Prod.ext (r231_residual_fixed_of_kernel o X.1 (congrArg Prod.fst h))
      (r231_residual_fixed_of_kernel o X.2 (congrArg Prod.snd h))

theorem r231_E0_idem (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231E0 o (r231E0 o X) = r231E0 o X :=
  (r231_E0_fixed_iff o _).mpr (Prod.ext (r231_residual_J_zero o X.1) (r231_residual_J_zero o X.2))

theorem r231_Ep_idem (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231Ep o (r231Ep o X) = r231Ep o X := by
  unfold r231Ep
  rw [r231_coords_lift,r226_plus_idempotent]

theorem r231_Em_idem (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231Em o (r231Em o X) = r231Em o X := by
  unfold r231Em
  rw [r231_coords_lift,r226_minus_idempotent]

theorem r231_Ep_Em_zero (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231Ep o (r231Em o X) = r231Zero o := by
  unfold r231Ep r231Em
  rw [r231_coords_lift,r226_plus_minus_zero]
  exact r226_P55_lift_zero o

theorem r231_Em_Ep_zero (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231Em o (r231Ep o X) = r231Zero o := by
  unfold r231Ep r231Em
  rw [r231_coords_lift,r226_minus_plus_zero]
  exact r226_P55_lift_zero o

theorem r231_coords_E0_zero (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231Coords o (r231E0 o X) = r226ZeroCoords := by
  obtain ⟨h1,h2⟩ := (r230_J_kernel_coefficients o _).mp (r231_residual_J_zero o X.1)
  obtain ⟨h3,h4⟩ := (r230_J_kernel_coefficients o _).mp (r231_residual_J_zero o X.2)
  exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)

theorem r231_E0_on_lift (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r231E0 o (r225P55Lift o c) = r231Zero o := by
  apply Prod.ext
  · apply (omegaHaarCompletion_difference_zero_iff o _ _).mpr
    exact (r230_support_on_plane o c.1.1 c.1.2).symm
  · apply (omegaHaarCompletion_difference_zero_iff o _ _).mpr
    exact (r230_support_on_plane o c.2.1 c.2.2).symm

theorem r231_E0_Ep_zero (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231E0 o (r231Ep o X) = r231Zero o := r231_E0_on_lift o _

theorem r231_E0_Em_zero (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231E0 o (r231Em o X) = r231Zero o := r231_E0_on_lift o _

theorem r231_Ep_E0_zero (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231Ep o (r231E0 o X) = r231Zero o := by
  unfold r231Ep
  rw [r231_coords_E0_zero]
  have h : r225PplusCoords r226ZeroCoords = r226ZeroCoords := by
    simp only [r225PplusCoords,r226ZeroCoords,neg_zero,zero_add,mul_zero]
  rw [h]
  exact r226_P55_lift_zero o

theorem r231_Em_E0_zero (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231Em o (r231E0 o X) = r231Zero o := by
  unfold r231Em
  rw [r231_coords_E0_zero]
  have h : r225PminusCoords r226ZeroCoords = r226ZeroCoords := by
    simp only [r225PminusCoords,r226ZeroCoords,neg_zero,zero_add,mul_zero]
  rw [h]
  exact r226_P55_lift_zero o

theorem r231_Ep_Em_sum (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r226AddLifted o (r231Ep o X) (r231Em o X) = r231S o X :=
  (r226_P55_reconstruction o (r231Coords o X)).trans (r231_support_lift o X).symm

theorem r231_residual_sum (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    omegaHaarCompletion_add o (r231Residual o X) (r230Support o X) = X := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r231Residual
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,LocalStar.sub_add_cancel']

theorem r231_resolution_identity (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r226AddLifted o (r231E0 o X) (r226AddLifted o (r231Ep o X) (r231Em o X)) = X := by
  rw [r231_Ep_Em_sum]
  exact Prod.ext (r231_residual_sum o X.1) (r231_residual_sum o X.2)

theorem r231_J_zero_part (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r225P55Jdiag o (r231E0 o X) = r231Zero o :=
  Prod.ext (r231_residual_J_zero o X.1) (r231_residual_J_zero o X.2)

theorem r231_J_plus_part (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r225P55Jdiag o (r231Ep o X) = Run2B05.externalScalar o (𝟘,𝟙) (r231Ep o X) :=
  r226_plus_image_eigen_lift o (r231Coords o X)

theorem r231_J_minus_part (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r225P55Jdiag o (r231Em o X) = Run2B05.externalScalar o (𝟘,-𝟙) (r231Em o X) :=
  r226_minus_image_eigen_lift o (r231Coords o X)

theorem r231_J_reconstruct (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r226AddLifted o (Run2B05.externalScalar o (𝟘,𝟙) (r231Ep o X))
      (Run2B05.externalScalar o (𝟘,-𝟙) (r231Em o X)) = r225P55Jdiag o X := by
  refine (r226_J_spectral_reconstruction o (r231Coords o X)).trans ?_
  rw [← r231_support_lift o X]
  exact Prod.ext (r230C_J_support o X.1) (r230C_J_support o X.2)

private theorem r231_pair_plane_support (o : OmegaNode TreeN.zero) (x y : TreeR QStar) (X : R174Vector o) :
    omegaHaarCompletion_pair o (r230Plane o x y) (r230Support o X) = omegaHaarCompletion_pair o (r230Plane o x y) X := by
  rw [← r230_support_selfAdjoint o (r230Plane o x y) X,r230_support_on_plane]

private theorem r231_pair_support_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) (X : R174Vector o) :
    omegaHaarCompletion_pair o (r230Support o X) (r230Plane o x y) = omegaHaarCompletion_pair o X (r230Plane o x y) := by
  rw [r230_support_selfAdjoint o X (r230Plane o x y),r230_support_on_plane]

theorem r231_herm_pull_right (o : OmegaNode TreeN.zero) (c : R225P55Coords) (X : R180ComplexVector o) :
    Run2B05.externalHermitian o (r225P55Lift o c) (r231S o X) = Run2B05.externalHermitian o (r225P55Lift o c) X := by
  rw [Run2B05.externalHermitian_coordinates,Run2B05.externalHermitian_coordinates]
  apply Prod.ext
  · change omegaHaarCompletion_pair o (r230Plane o c.1.1 c.1.2) (r230Support o X.1) + omegaHaarCompletion_pair o (r230Plane o c.2.1 c.2.2) (r230Support o X.2) = omegaHaarCompletion_pair o (r230Plane o c.1.1 c.1.2) X.1 + omegaHaarCompletion_pair o (r230Plane o c.2.1 c.2.2) X.2
    rw [r231_pair_plane_support,r231_pair_plane_support]
  · change omegaHaarCompletion_pair o (r230Plane o c.1.1 c.1.2) (r230Support o X.2) + -omegaHaarCompletion_pair o (r230Plane o c.2.1 c.2.2) (r230Support o X.1) = omegaHaarCompletion_pair o (r230Plane o c.1.1 c.1.2) X.2 + -omegaHaarCompletion_pair o (r230Plane o c.2.1 c.2.2) X.1
    rw [r231_pair_plane_support,r231_pair_plane_support]

theorem r231_herm_pull_left (o : OmegaNode TreeN.zero) (c : R225P55Coords) (X : R180ComplexVector o) :
    Run2B05.externalHermitian o (r231S o X) (r225P55Lift o c) = Run2B05.externalHermitian o X (r225P55Lift o c) := by
  rw [Run2B05.externalHermitian_symmetry o (r225P55Lift o c) (r231S o X),
    Run2B05.externalHermitian_symmetry o (r225P55Lift o c) X,r231_herm_pull_right]

theorem r231_Ep_selfAdjoint (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r231Ep o X) Y = Run2B05.externalHermitian o X (r231Ep o Y) := by
  unfold r231Ep
  rw [← r231_herm_pull_right o _ Y,← r231_herm_pull_left o _ X,r231_support_lift o X,r231_support_lift o Y]
  exact r226_plus_hermitian_selfadjoint o _ _

theorem r231_Em_selfAdjoint (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r231Em o X) Y = Run2B05.externalHermitian o X (r231Em o Y) := by
  unfold r231Em
  rw [← r231_herm_pull_right o _ Y,← r231_herm_pull_left o _ X,r231_support_lift o X,r231_support_lift o Y]
  exact r226_minus_hermitian_selfadjoint o _ _

theorem r231_E0_selfAdjoint (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r231E0 o X) Y = Run2B05.externalHermitian o X (r231E0 o Y) := by
  have h := r231_residual_selfAdjoint o
  unfold R165SelfAdjoint at h
  simp only [Run2B05.externalHermitian_coordinates,r231E0,h]

theorem r231_Ep_Em_orthogonal (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r231Ep o X) (r231Em o Y) = (𝟘,𝟘) :=
  r226_projectors_hermitian_orthogonal o _ _

theorem r231_E0_Ep_orthogonal (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r231E0 o X) (r231Ep o Y) = (𝟘,𝟘) := by
  rw [r231_E0_selfAdjoint,r231_E0_Ep_zero]
  simp only [Run2B05.externalHermitian_coordinates,r231Zero,omegaHaarCompletion_pair_zero_right,neg_zero,zero_add]

theorem r231_E0_Em_orthogonal (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    Run2B05.externalHermitian o (r231E0 o X) (r231Em o Y) = (𝟘,𝟘) := by
  rw [r231_E0_selfAdjoint,r231_E0_Em_zero]
  simp only [Run2B05.externalHermitian_coordinates,r231Zero,omegaHaarCompletion_pair_zero_right,neg_zero,zero_add]

theorem r231_Ep_witness_nonzero (o : OmegaNode TreeN.zero) :
    r231Ep o (r225P55Lift o r225EplusCoords) ≠ r231Zero o := by
  unfold r231Ep
  rw [r231_coords_lift]
  exact r226_plus_witness_nonzero o

theorem r231_Em_witness_nonzero (o : OmegaNode TreeN.zero) :
    r231Em o (r225P55Lift o r225EminusCoords) ≠ r231Zero o := by
  unfold r231Em
  rw [r231_coords_lift]
  exact r226_minus_witness_nonzero o

theorem r231_coords_add (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    r231Coords o (r226AddLifted o X Y) = r226AddCoords (r231Coords o X) (r231Coords o Y) := by
  simp only [r231Coords,r226AddLifted,r226AddCoords,r229MiddleCoefficient,r230SecondCoefficient,
    r230_inverse_energy_one,one_mul,omegaHaarCompletion_pair_add_left]

theorem r231_coords_scalar (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (X : R180ComplexVector o) :
    r231Coords o (Run2B05.externalScalar o q X) = r226ScalarCoords q (r231Coords o X) := by
  simp only [r231Coords,Run2B05.externalScalar,r226ScalarCoords,r229MiddleCoefficient,r230SecondCoefficient,
    r230_inverse_energy_one,one_mul,r169Frame_pair_left]

theorem r231_Ep_add (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    r231Ep o (r226AddLifted o X Y) = r226AddLifted o (r231Ep o X) (r231Ep o Y) := by
  unfold r231Ep
  rw [r231_coords_add,r226_plus_additive,r226_P55_lift_add]

theorem r231_Em_add (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    r231Em o (r226AddLifted o X Y) = r226AddLifted o (r231Em o X) (r231Em o Y) := by
  unfold r231Em
  rw [r231_coords_add,r226_minus_additive,r226_P55_lift_add]

theorem r231_Ep_scalar (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (X : R180ComplexVector o) :
    r231Ep o (Run2B05.externalScalar o q X) = Run2B05.externalScalar o q (r231Ep o X) := by
  unfold r231Ep
  rw [r231_coords_scalar,r226_plus_scalar_linear,r226_P55_scalar]

theorem r231_Em_scalar (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (X : R180ComplexVector o) :
    r231Em o (Run2B05.externalScalar o q X) = Run2B05.externalScalar o q (r231Em o X) := by
  unfold r231Em
  rw [r231_coords_scalar,r226_minus_scalar_linear,r226_P55_scalar]

theorem r231_E0_add (o : OmegaNode TreeN.zero) (X Y : R180ComplexVector o) :
    r231E0 o (r226AddLifted o X Y) = r226AddLifted o (r231E0 o X) (r231E0 o Y) :=
  Prod.ext (r176SelfAdjoint_add o _ (r231_residual_selfAdjoint o) X.1 Y.1)
    (r176SelfAdjoint_add o _ (r231_residual_selfAdjoint o) X.2 Y.2)

theorem r231_E0_scalar (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (X : R180ComplexVector o) :
    r231E0 o (Run2B05.externalScalar o q X) = Run2B05.externalScalar o q (r231E0 o X) :=
  Prod.ext (r176SelfAdjoint_frame o _ (r231_residual_selfAdjoint o) X.1 X.2 q.1 (-q.2))
    (r176SelfAdjoint_frame o _ (r231_residual_selfAdjoint o) X.1 X.2 q.2 q.1)

theorem r231_E0_witness_nonzero (o : OmegaNode TreeN.zero) :
    ∃ X : R180ComplexVector o, r231E0 o X = X ∧ X ≠ r231Zero o := by
  refine ⟨(r227BranchVector o TreeN.zero,omegaHaarCompletion_zero o),?_,?_⟩
  · apply (r231_E0_fixed_iff o _).mpr
    exact Prod.ext (r230_J_endpoint_one o _ (r227_angle_mode_one o).1.1 (r227_angle_mode_one o).1.2) (r230C_J_zero o)
  · intro h
    exact (r227_angle_mode_one o).2 (congrArg Prod.fst h)

private theorem r231_plus_line_coords (c : R225P55Coords) (h : r225Jcoords c = r225Icoords c) :
    c = r226ScalarCoords (c.1.1,c.1.2) r225EplusCoords := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  have hs : s = y := congrArg (fun z : R225P55Coords => z.2.2) h
  have ht : t = -x := by
    have he := congrArg (fun z : R225P55Coords => -z.2.1) h
    change -(-t) = -x at he
    rw [neg_neg] at he
    exact he
  simp only [r226ScalarCoords,r225EplusCoords,mul_one,mul_zero,mul_neg,neg_neg,zero_add,add_zero,hs,ht]

private theorem r231_minus_line_coords (c : R225P55Coords) (h : r225Jcoords c = r225MinusIcoords c) :
    c = r226ScalarCoords (c.1.1,-c.1.2) r225EminusCoords := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  have hs : s = -y := congrArg (fun z : R225P55Coords => z.2.2) h
  have ht : t = x := by
    have he := congrArg (fun z : R225P55Coords => -z.2.1) h
    change -(-t) = -(-x) at he
    simp only [neg_neg] at he
    exact he
  simp only [r226ScalarCoords,r225EminusCoords,mul_one,mul_zero,neg_neg,zero_add,add_zero,hs,ht]

theorem r231_Ep_fixed_iff_line (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231Ep o X = X ↔ ∃ q : r173RotationCoord, X = Run2B05.externalScalar o q (r225P55Lift o r225EplusCoords) := by
  constructor
  · intro h
    let c := r225PplusCoords (r231Coords o X)
    have hc : r225P55Lift o c = X := h
    have he := r231_plus_line_coords c (r226_plus_image_eigen (r231Coords o X))
    refine ⟨(c.1.1,c.1.2),hc.symm.trans ?_⟩
    exact (congrArg (r225P55Lift o) he).trans (r226_P55_scalar o _ _).symm
  · rintro ⟨q,h⟩
    rw [h,r231_Ep_scalar]
    apply congrArg (Run2B05.externalScalar o q)
    unfold r231Ep
    rw [r231_coords_lift,r226_plus_witness_fixed]

theorem r231_Em_fixed_iff_line (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r231Em o X = X ↔ ∃ q : r173RotationCoord, X = Run2B05.externalScalar o q (r225P55Lift o r225EminusCoords) := by
  constructor
  · intro h
    let c := r225PminusCoords (r231Coords o X)
    have hc : r225P55Lift o c = X := h
    have he := r231_minus_line_coords c (r226_minus_image_eigen (r231Coords o X))
    refine ⟨(c.1.1,-c.1.2),hc.symm.trans ?_⟩
    exact (congrArg (r225P55Lift o) he).trans (r226_P55_scalar o _ _).symm
  · rintro ⟨q,h⟩
    rw [h,r231_Em_scalar]
    apply congrArg (Run2B05.externalScalar o q)
    unfold r231Em
    rw [r231_coords_lift,r226_minus_witness_fixed]

end LocalStar.Rootless
