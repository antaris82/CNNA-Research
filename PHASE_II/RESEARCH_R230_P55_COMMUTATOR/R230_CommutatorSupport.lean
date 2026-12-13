import Rootless_Global.G590HaarConcreteNormalizerBridge
import Rootless_Global.G573HaarAngleSpectralDefect
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_SpectralProjectors
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

abbrev r230P (o : OmegaNode TreeN.zero) := omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o)
abbrev r230Q (o : OmegaNode TreeN.zero) := omegaHaarCompletion_reminimize o (omegaHaarWitnessTernaryIndex o)
abbrev r230C (o : OmegaNode TreeN.zero) := omegaHaarCompletion_commutator o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
abbrev r230J (o : OmegaNode TreeN.zero) := omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
abbrev r230V (o : OmegaNode TreeN.zero) := r230J o (r229Witness o)
abbrev r230Plane (o : OmegaNode TreeN.zero) := omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer (r229Witness o)

def r230SecondCoefficient (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) : TreeR QStar :=
  TreeR.ofQ (inv r229WitnessEnergyQ) * omegaHaarCompletion_pair o X (r230V o)

theorem r230_J_skew (o : OmegaNode TreeN.zero) : OmegaHaarSkewOperator o (r230J o) :=
  omegaHaarSpectralComplex_skew o _ _ _

theorem r230_J_add (o : OmegaNode TreeN.zero) (X Y : OmegaHaarNamedEnergyCompletion o) :
    r230J o (omegaHaarCompletion_add o X Y) = omegaHaarCompletion_add o (r230J o X) (r230J o Y) :=
  omegaHaarSkewOperator_add o _ (r230_J_skew o) X Y

theorem r230_J_scale (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) (r : TreeR QStar) :
    r230J o (omegaHaarCompletion_scale o r X) = omegaHaarCompletion_scale o r (r230J o X) :=
  omegaHaarSkewOperator_scale o _ (r230_J_skew o) X r

theorem r230_P_W (o : OmegaNode TreeN.zero) : r230P o (r229Witness o) = r229Witness o :=
  (r96E_P55 o).1.1

theorem r230_P_V (o : OmegaNode TreeN.zero) : r230P o (r230V o) = omegaHaarCompletion_zero o :=
  omegaHaarSpectralComplex_mode_transverse o _ _ _ _ _ (r96E_P55 o).1

theorem r230_quad_fixed (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o)
    (h : r230P o X = X) (c0 c1 c2 : TreeR QStar) :
    r230P o (r229Quad o c0 c1 c2 X) = r229Quad o c0 c1 c2 X := by
  unfold r230P at h ⊢
  unfold r229Quad
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,h,omegaHaarAngle_fixed_range]

theorem r230_J_endpoint_zero (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o)
    (hP : r230P o X = X) (hA : r229A o X = omegaHaarCompletion_scale o 𝟘 X) :
    r230J o X = omegaHaarCompletion_zero o := by
  have hz := hA.trans (omegaHaarCompletion_scale_zero o X)
  have hAA : r229A o (r229A o X) = r229A o X := by
    calc
      _ = r229A o (omegaHaarCompletion_zero o) := congrArg (r229A o) hz
      _ = omegaHaarCompletion_zero o := by
        unfold r229A omegaHaarAngle
        simp only [omegaHaarCompletion_reminimize_zero]
      _ = _ := hz.symm
  have hc := (omegaHaarAngle_square_fixed_iff o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarWitnessTernaryIndex o) X hP).mp hAA
  unfold r230J omegaHaarSpectralComplex
  rw [hc,omegaHaarCompletion_scale_zeroVector]

theorem r230_J_endpoint_one (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o)
    (hP : r230P o X = X) (hA : r229A o X = omegaHaarCompletion_scale o 𝟙 X) :
    r230J o X = omegaHaarCompletion_zero o := by
  have hz := hA.trans (omegaHaarCompletion_scale_one o X)
  have hc := (omegaHaarAngle_square_fixed_iff o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarWitnessTernaryIndex o) X hP).mp (congrArg (r229A o) hz)
  unfold r230J omegaHaarSpectralComplex
  rw [hc,omegaHaarCompletion_scale_zeroVector]

theorem r230_coefficient_P (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r229MiddleCoefficient o (r230P o X) = r229MiddleCoefficient o X := by
  unfold r229MiddleCoefficient
  exact congrArg (fun t : TreeR QStar => TreeR.ofQ (inv r229WitnessEnergyQ)*t)
    ((omegaHaarCompletion_reminimize_selfAdjoint o (omegaHaarWitnessBinaryIndex o) X (r229Witness o)).trans
      (congrArg (omegaHaarCompletion_pair o X) (r230_P_W o)))

theorem r230_J_on_P (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o (r230P o X) = omegaHaarCompletion_scale o (r229MiddleCoefficient o X) (r230V o) := by
  let Y := r230P o X
  have hp : r230P o Y = Y := omegaHaarCompletion_reminimize_idem o _ X
  have h0 : r230P o (r229E_zero o Y) = r229E_zero o Y := r230_quad_fixed o Y hp _ _ _
  have h1 : r230P o (r229E_one o Y) = r229E_one o Y := r230_quad_fixed o Y hp _ _ _
  have hz := r230_J_endpoint_zero o (r229E_zero o Y) h0 (r229_E_zero_eigen o Y)
  have ho := r230_J_endpoint_one o (r229E_one o Y) h1 (r229_E_one_eigen o Y)
  have h := congrArg (r230J o) (r229_E_sum o Y)
  rw [r230_J_add,r230_J_add,hz,ho,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add] at h
  refine h.symm.trans ?_
  refine (congrArg (r230J o) (r229_middle_rank_one o Y)).trans ?_
  refine (r230_J_scale o (r229Witness o) (r229MiddleCoefficient o Y)).trans ?_
  exact congrArg (fun c => omegaHaarCompletion_scale o c (r230V o)) (r230_coefficient_P o X)

theorem r230_P_on_J (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230P o (r230J o X) = omegaHaarCompletion_scale o (-r230SecondCoefficient o X) (r229Witness o) := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  calc
    _ = omegaHaarCompletion_pair o (r230P o Y) (r230J o X) :=
      (omegaHaarCompletion_reminimize_selfAdjoint o (omegaHaarWitnessBinaryIndex o) Y (r230J o X)).symm
    _ = -omegaHaarCompletion_pair o (r230J o (r230P o Y)) X :=
      omegaHaarSkewOperator_pair_right o _ (r230_J_skew o) _ _
    _ = _ := by
      rw [r230_J_on_P,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
      unfold r229MiddleCoefficient r230SecondCoefficient
      rw [omegaHaarCompletion_pair_comm o (r230V o) X,neg_mul,
        mul_right_comm (TreeR.ofQ (inv r229WitnessEnergyQ)) (omegaHaarCompletion_pair o Y (r229Witness o)) (omegaHaarCompletion_pair o X (r230V o))]

theorem r230_J_offdiagonal (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o X = omegaHaarCompletion_add o (r230P o (r230J o X)) (r230J o (r230P o X)) := by
  unfold r230J r230P omegaHaarSpectralComplex
  rw [omegaHaarCompletion_reminimize_scale,← omegaHaarCompletion_scale_add]
  apply congrArg (omegaHaarCompletion_scale o r162SevenNormalizer)
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_idem o (omegaHaarWitnessBinaryIndex o) X]
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  exact (CRing.sub_add_sub _ _ _).symm

theorem r230_J_formula (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o X = r230Plane o (-r230SecondCoefficient o X) (r229MiddleCoefficient o X) := by
  change r230J o X = omegaHaarCompletion_add o
    (omegaHaarCompletion_scale o (-r230SecondCoefficient o X) (r229Witness o))
    (omegaHaarCompletion_scale o (r229MiddleCoefficient o X) (r230V o))
  refine (r230_J_offdiagonal o X).trans ?_
  rw [r230_P_on_J,r230_J_on_P]

theorem r230_J_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r230J o (r230Plane o x y) = r230Plane o (-y) x :=
  omegaHaarSpectralPlane_complex o _ _ _ _ _ (r96E_P55 o).1 r163BinaryNormalizer_normalizes x y

theorem r230_J_image_iff (o : OmegaNode TreeN.zero) (Y : OmegaHaarNamedEnergyCompletion o) :
    (∃ X : OmegaHaarNamedEnergyCompletion o, r230J o X = Y) ↔
      ∃ x y : TreeR QStar, Y = r230Plane o x y := by
  constructor
  · intro h
    obtain ⟨X,hX⟩ := h
    exact ⟨-r230SecondCoefficient o X,r229MiddleCoefficient o X,hX.symm.trans (r230_J_formula o X)⟩
  · intro h
    obtain ⟨x,y,hy⟩ := h
    refine ⟨r230Plane o y (-x),?_⟩
    rw [r230_J_plane,neg_neg]
    exact hy.symm

theorem r230_plane_injective (o : OmegaNode TreeN.zero) (x y s t : TreeR QStar)
    (h : r230Plane o x y = r230Plane o s t) : x = s ∧ y = t :=
  r163BinaryCoordinates_injective o (r96E_P55 o).1 x y s t h

def r230Support (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) : OmegaHaarNamedEnergyCompletion o :=
  r230Plane o (r229MiddleCoefficient o X) (r230SecondCoefficient o X)

theorem r230_support_on_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r230Support o (r230Plane o x y) = r230Plane o x y := by
  have h1 : r229MiddleCoefficient o (r230Plane o x y) = x := by
    unfold r229MiddleCoefficient
    rw [omegaHaarCompletion_pair_comm o (r230Plane o x y) (r229Witness o)]
    rw [show omegaHaarCompletion_pair o (r229Witness o) (r230Plane o x y) = x * omegaHaarCompletion_pair o (r229Witness o) (r229Witness o) from
      omegaHaarSpectralPlane_pair_left o _ _ _ _ x y]
    rw [mul_left_comm,r229_witness_energy_inv,mul_one]
  have h2 : r230SecondCoefficient o (r230Plane o x y) = y := by
    unfold r230SecondCoefficient
    rw [omegaHaarCompletion_pair_comm o (r230Plane o x y) (r230V o)]
    rw [show omegaHaarCompletion_pair o (r230V o) (r230Plane o x y) = y * omegaHaarCompletion_pair o (r229Witness o) (r229Witness o) from
      omegaHaarSpectralPlane_pair_right o _ _ _ _ _ (r96E_P55 o).1 r163BinaryNormalizer_normalizes x y]
    rw [mul_left_comm,r229_witness_energy_inv,mul_one]
  unfold r230Support
  rw [h1,h2]

theorem r230_support_idem (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230Support o (r230Support o X) = r230Support o X :=
  r230_support_on_plane o _ _

theorem r230_support_selfAdjoint (o : OmegaNode TreeN.zero) (X Y : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_pair o (r230Support o X) Y = omegaHaarCompletion_pair o X (r230Support o Y) := by
  unfold r230Support r230Plane omegaHaarSpectralPlane r229MiddleCoefficient r230SecondCoefficient
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm o (r229Witness o) Y,omegaHaarCompletion_pair_comm o (r230V o) Y,
    mul_right_comm (TreeR.ofQ (inv r229WitnessEnergyQ)) (omegaHaarCompletion_pair o X (r229Witness o)),
    mul_right_comm (TreeR.ofQ (inv r229WitnessEnergyQ)) (omegaHaarCompletion_pair o X (r230V o))]

theorem r230_J_square_support (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o (r230J o X) = omegaHaarCompletion_neg o (r230Support o X) := by
  refine (congrArg (r230J o) (r230_J_formula o X)).trans ?_
  refine (r230_J_plane o _ _).trans ?_
  exact (omegaHaarSpectralPlane_neg o _ _ _ _ _ _).symm

theorem r230_support_image_iff (o : OmegaNode TreeN.zero) (Y : OmegaHaarNamedEnergyCompletion o) :
    r230Support o Y = Y ↔ ∃ x y : TreeR QStar, Y = r230Plane o x y := by
  constructor
  · intro h
    exact ⟨r229MiddleCoefficient o Y,r230SecondCoefficient o Y,h.symm⟩
  · intro h
    obtain ⟨x,y,hy⟩ := h
    rw [hy]
    exact r230_support_on_plane o x y

theorem r230_J_cube (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o (r230J o (r230J o X)) = omegaHaarCompletion_neg o (r230J o X) := by
  obtain ⟨x,y,h⟩ := (r230_J_image_iff o (r230J o X)).mp ⟨X,rfl⟩
  refine (congrArg (fun v => r230J o (r230J o v)) h).trans ?_
  refine (r163BinaryComplex_square o (r96E_P55 o).1 x y).trans ?_
  exact congrArg (omegaHaarCompletion_neg o) h.symm

def r230InverseNormalizer : TreeR QStar := r162SevenNormalizer * ((𝟙 + -r229L)*r229L)

theorem r230_inverse_normalizer : r230InverseNormalizer * r162SevenNormalizer = 𝟙 := by
  unfold r230InverseNormalizer
  rw [mul_right_comm]
  exact r163BinaryNormalizer_normalizes

theorem r230_C_from_J (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230C o X = omegaHaarCompletion_scale o r230InverseNormalizer (r230J o X) := by
  unfold r230J omegaHaarSpectralComplex
  rw [omegaHaarCompletion_scale_mul,r230_inverse_normalizer,omegaHaarCompletion_scale_one]

theorem r230_C_image_iff (o : OmegaNode TreeN.zero) (Y : OmegaHaarNamedEnergyCompletion o) :
    (∃ X : OmegaHaarNamedEnergyCompletion o, r230C o X = Y) ↔
      ∃ x y : TreeR QStar, Y = r230Plane o x y := by
  constructor
  · intro h
    obtain ⟨X,hX⟩ := h
    have hJ := r230_J_formula o X
    refine ⟨r230InverseNormalizer * (-r230SecondCoefficient o X),r230InverseNormalizer * r229MiddleCoefficient o X,?_⟩
    refine hX.symm.trans ((r230_C_from_J o X).trans ?_)
    rw [hJ]
    unfold r230Plane omegaHaarSpectralPlane
    rw [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
  · intro h
    obtain ⟨X,hX⟩ := (r230_J_image_iff o Y).mpr h
    refine ⟨omegaHaarCompletion_scale o r162SevenNormalizer X,?_⟩
    refine (omegaHaarSkewOperator_scale o (r230C o) (omegaHaarSkewOperator_commutator o _ _) X r162SevenNormalizer).trans ?_
    exact hX

theorem r230_J_kernel_coefficients (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o X = omegaHaarCompletion_zero o ↔
      r229MiddleCoefficient o X = 𝟘 ∧ r230SecondCoefficient o X = 𝟘 := by
  have hz : r230Plane o 𝟘 𝟘 = omegaHaarCompletion_zero o := by
    unfold r230Plane omegaHaarSpectralPlane
    simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
  constructor
  · intro h
    obtain ⟨hy,hx⟩ := r230_plane_injective o _ _ _ _ ((r230_J_formula o X).symm.trans (h.trans hz.symm))
    have hyy := congrArg (fun t : TreeR QStar => -t) hy
    rw [neg_neg,neg_zero] at hyy
    exact ⟨hx,hyy⟩
  · intro h
    rw [r230_J_formula,h.1,h.2,neg_zero]
    exact hz

theorem r230_J_kernel_orthogonal (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o X = omegaHaarCompletion_zero o ↔
      omegaHaarCompletion_pair o X (r229Witness o) = 𝟘 ∧ omegaHaarCompletion_pair o X (r230V o) = 𝟘 := by
  rw [r230_J_kernel_coefficients]
  constructor
  · intro h
    constructor
    · have e := r229_middle_coefficient_pair o X
      rw [h.1,zero_mul] at e
      exact e.symm
    · have e : r230SecondCoefficient o X * omegaHaarCompletion_pair o (r229Witness o) (r229Witness o) =
          omegaHaarCompletion_pair o X (r230V o) := by
        unfold r230SecondCoefficient
        rw [mul_right_comm,r229_witness_energy_inv,one_mul]
      rw [h.2,zero_mul] at e
      exact e.symm
  · intro h
    unfold r229MiddleCoefficient r230SecondCoefficient
    constructor
    · rw [h.1,mul_zero]
    · rw [h.2,mul_zero]

theorem r230_sub_swap (a b c : TreeR QStar) :
    (b + -c) + (a + -b) = a + -c :=
  (add_comm (b + -c) (a + -b)).trans (CRing.sub_add_sub a b c)

theorem r230_J_offdiagonal_Q (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o X = omegaHaarCompletion_add o (r230Q o (r230J o X)) (r230J o (r230Q o X)) := by
  unfold r230J r230Q omegaHaarSpectralComplex
  rw [omegaHaarCompletion_reminimize_scale,← omegaHaarCompletion_scale_add]
  apply congrArg (omegaHaarCompletion_scale o r162SevenNormalizer)
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_idem o (omegaHaarWitnessTernaryIndex o) X]
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  exact (r230_sub_swap _ _ _).symm

theorem r230_offdiagonal_image (o : OmegaNode TreeN.zero)
    (F : OmegaHaarNamedEnergyCompletion o → OmegaHaarNamedEnergyCompletion o)
    (h : ∀ X, r230J o X = omegaHaarCompletion_add o (F (r230J o X)) (r230J o (F X)))
    (X : OmegaHaarNamedEnergyCompletion o) :
    F (r230J o X) = r230J o (omegaHaarCompletion_difference o X (F X)) := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarSkewOperator_difference o _ (r230_J_skew o),omegaHaarCompletion_pair_difference_right]
  have he := congrArg (omegaHaarCompletion_pair o Y) (h X)
  rw [omegaHaarCompletion_pair_add_right] at he
  rw [he,add_assoc,add_neg_cancel,add_zero]

theorem r230_P_plane_invariant (o : OmegaNode TreeN.zero) (Y : OmegaHaarNamedEnergyCompletion o)
    (h : ∃ x y : TreeR QStar, Y = r230Plane o x y) : ∃ x y : TreeR QStar, r230P o Y = r230Plane o x y := by
  obtain ⟨X,hX⟩ := (r230_J_image_iff o Y).mpr h
  apply (r230_J_image_iff o (r230P o Y)).mp
  refine ⟨omegaHaarCompletion_difference o X (r230P o X),?_⟩
  exact (r230_offdiagonal_image o (r230P o) (r230_J_offdiagonal o) X).symm.trans (congrArg (r230P o) hX)

theorem r230_Q_plane_invariant (o : OmegaNode TreeN.zero) (Y : OmegaHaarNamedEnergyCompletion o)
    (h : ∃ x y : TreeR QStar, Y = r230Plane o x y) : ∃ x y : TreeR QStar, r230Q o Y = r230Plane o x y := by
  obtain ⟨X,hX⟩ := (r230_J_image_iff o Y).mpr h
  apply (r230_J_image_iff o (r230Q o Y)).mp
  refine ⟨omegaHaarCompletion_difference o X (r230Q o X),?_⟩
  exact (r230_offdiagonal_image o (r230Q o) (r230_J_offdiagonal_Q o) X).symm.trans (congrArg (r230Q o) hX)

end LocalStar.Rootless
