import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R247_GLOBAL_ORDER.R247_CompressionAlgebra
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

structure R252RankData (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) where
  l : TreeR QStar
  n : TreeR QStar
  r : TreeR QStar
  kappa : TreeR QStar
  U : R174Vector o
  mode : OmegaHaarAngleMode o a d l U
  nonzero : U ≠ omegaHaarCompletion_zero o
  norm : (r*r)*((𝟙 + -l)*l) = 𝟙
  poly : ∀ X : R174Vector o, r228AnglePoly o a d l X = omegaHaarCompletion_zero o
  normN : n*((𝟙 + -l)*l) = 𝟙
  invEnergy : kappa*omegaHaarCompletion_pair o U U = 𝟙
  rankOne : ∀ X : R174Vector o, r247Emid o a d l n X =
    omegaHaarCompletion_scale o (kappa*omegaHaarCompletion_pair o X U) U

section
variable {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex}

abbrev r252J (D : R252RankData o a d) := omegaHaarSpectralComplex o a d D.r
abbrev r252V (D : R252RankData o a d) := r252J D D.U
abbrev r252Plane (D : R252RankData o a d) := omegaHaarSpectralPlane o a d D.r D.U
abbrev r252CoeffU (D : R252RankData o a d) (X : R174Vector o) := D.kappa*omegaHaarCompletion_pair o X D.U
abbrev r252CoeffV (D : R252RankData o a d) (X : R174Vector o) := D.kappa*omegaHaarCompletion_pair o X (r252V D)

theorem r252_J_endpoint (D : R252RankData o a d) (X : R174Vector o)
    (hP : r247P o a X = X) (hAA : omegaHaarAngle o a d (omegaHaarAngle o a d X) = omegaHaarAngle o a d X) :
    r252J D X = omegaHaarCompletion_zero o := by
  have hc := (omegaHaarAngle_square_fixed_iff o a d X hP).mp hAA
  unfold r252J omegaHaarSpectralComplex
  rw [hc,omegaHaarCompletion_scale_zeroVector]

theorem r252_J_endpoint_zero (D : R252RankData o a d) (X : R174Vector o)
    (hP : r247P o a X = X) (hA : omegaHaarAngle o a d X = omegaHaarCompletion_scale o 𝟘 X) :
    r252J D X = omegaHaarCompletion_zero o := by
  have hz := hA.trans (omegaHaarCompletion_scale_zero o X)
  apply r252_J_endpoint D X hP
  calc
    _ = omegaHaarAngle o a d (omegaHaarCompletion_zero o) := congrArg (omegaHaarAngle o a d) hz
    _ = omegaHaarCompletion_zero o := by unfold omegaHaarAngle; simp only [omegaHaarCompletion_reminimize_zero]
    _ = _ := hz.symm

theorem r252_J_endpoint_one (D : R252RankData o a d) (X : R174Vector o)
    (hP : r247P o a X = X) (hA : omegaHaarAngle o a d X = omegaHaarCompletion_scale o 𝟙 X) :
    r252J D X = omegaHaarCompletion_zero o :=
  r252_J_endpoint D X hP (congrArg (omegaHaarAngle o a d) (hA.trans (omegaHaarCompletion_scale_one o X)))

theorem r252_coeff_P (D : R252RankData o a d) (X : R174Vector o) : r252CoeffU D (r247P o a X) = r252CoeffU D X :=
  congrArg (fun t : TreeR QStar => D.kappa*t)
    ((omegaHaarCompletion_reminimize_selfAdjoint o a X D.U).trans
      (congrArg (omegaHaarCompletion_pair o X) D.mode.1))

theorem r252_J_add (D : R252RankData o a d) (X Y : R174Vector o) :
    r252J D (omegaHaarCompletion_add o X Y) = omegaHaarCompletion_add o (r252J D X) (r252J D Y) :=
  omegaHaarSkewOperator_add o _ (omegaHaarSpectralComplex_skew o a d D.r) X Y

theorem r252_J_scale (D : R252RankData o a d) (X : R174Vector o) (s : TreeR QStar) :
    r252J D (omegaHaarCompletion_scale o s X) = omegaHaarCompletion_scale o s (r252J D X) :=
  omegaHaarSkewOperator_scale o _ (omegaHaarSpectralComplex_skew o a d D.r) X s

theorem r252_J_on_P (D : R252RankData o a d) (X : R174Vector o) :
    r252J D (r247P o a X) = omegaHaarCompletion_scale o (r252CoeffU D X) (r252V D) := by
  let Y := r247P o a X
  have hp : r247P o a Y = Y := omegaHaarCompletion_reminimize_idem o a X
  have h0 : r247P o a (r247E0 o a d D.l D.n Y) = r247E0 o a d D.l D.n Y := r247_quad_fixed o a d _ _ _ Y hp
  have h1 : r247P o a (r247E1 o a d D.l D.n Y) = r247E1 o a d D.l D.n Y := r247_quad_fixed o a d _ _ _ Y hp
  have hz := r252_J_endpoint_zero D _ h0 (r247_E_zero_eigen o a d D.l D.n D.poly D.normN Y)
  have ho := r252_J_endpoint_one D _ h1 (r247_E_one_eigen o a d D.l D.n D.poly Y)
  have h := congrArg (r252J D) (r247_E_sum o a d D.l D.n Y)
  rw [r252_J_add,r252_J_add,hz,ho,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add] at h
  refine h.symm.trans ?_
  refine (congrArg (r252J D) (D.rankOne Y)).trans ?_
  refine (r252_J_scale D D.U (r252CoeffU D Y)).trans ?_
  exact congrArg (fun c => omegaHaarCompletion_scale o c (r252V D)) (r252_coeff_P D X)

theorem r252_P_on_J (D : R252RankData o a d) (X : R174Vector o) :
    r247P o a (r252J D X) = omegaHaarCompletion_scale o (-r252CoeffV D X) D.U := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  calc
    _ = omegaHaarCompletion_pair o (r247P o a Y) (r252J D X) :=
      (omegaHaarCompletion_reminimize_selfAdjoint o a Y (r252J D X)).symm
    _ = -omegaHaarCompletion_pair o (r252J D (r247P o a Y)) X :=
      omegaHaarSkewOperator_pair_right o _ (omegaHaarSpectralComplex_skew o a d D.r) _ _
    _ = _ := by
      rw [r252_J_on_P,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
      unfold r252CoeffU r252CoeffV
      rw [omegaHaarCompletion_pair_comm o (r252V D) X,neg_mul,
        mul_right_comm D.kappa (omegaHaarCompletion_pair o Y D.U) (omegaHaarCompletion_pair o X (r252V D))]

theorem r252_offdiag_P (D : R252RankData o a d) (X : R174Vector o) :
    r252J D X = omegaHaarCompletion_add o (r247P o a (r252J D X)) (r252J D (r247P o a X)) := by
  unfold r252J r247P omegaHaarSpectralComplex
  rw [omegaHaarCompletion_reminimize_scale,← omegaHaarCompletion_scale_add]
  apply congrArg (omegaHaarCompletion_scale o D.r)
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_idem o a X]
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  exact (CRing.sub_add_sub _ _ _).symm

theorem r252_offdiag_Q (D : R252RankData o a d) (X : R174Vector o) :
    r252J D X = omegaHaarCompletion_add o (r247P o d (r252J D X)) (r252J D (r247P o d X)) := by
  unfold r252J r247P omegaHaarSpectralComplex
  rw [omegaHaarCompletion_reminimize_scale,← omegaHaarCompletion_scale_add]
  apply congrArg (omegaHaarCompletion_scale o D.r)
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_idem o d X]
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  exact (r230_sub_swap _ _ _).symm

theorem r252_J_formula (D : R252RankData o a d) (X : R174Vector o) :
    r252J D X = r252Plane D (-r252CoeffV D X) (r252CoeffU D X) := by
  change r252J D X = omegaHaarCompletion_add o
    (omegaHaarCompletion_scale o (-r252CoeffV D X) D.U)
    (omegaHaarCompletion_scale o (r252CoeffU D X) (r252V D))
  refine (r252_offdiag_P D X).trans ?_
  rw [r252_P_on_J,r252_J_on_P]

theorem r252_J_plane (D : R252RankData o a d) (x y : TreeR QStar) :
    r252J D (r252Plane D x y) = r252Plane D (-y) x :=
  omegaHaarSpectralPlane_complex o a d D.r D.l D.U D.mode D.norm x y

theorem r252_plane_injective (D : R252RankData o a d) (x y s t : TreeR QStar)
    (h : r252Plane D x y = r252Plane D s t) : x = s ∧ y = t :=
  omegaHaarSpectralPlane_coordinates_injective o a d D.r D.l D.U D.mode D.norm D.nonzero x y s t h

theorem r252_J_image (D : R252RankData o a d) (Y : R174Vector o) :
    (∃ X : R174Vector o, r252J D X = Y) ↔ ∃ x y : TreeR QStar, Y = r252Plane D x y := by
  constructor
  · rintro ⟨X,hX⟩
    exact ⟨-r252CoeffV D X,r252CoeffU D X,hX.symm.trans (r252_J_formula D X)⟩
  · rintro ⟨x,y,hy⟩
    refine ⟨r252Plane D y (-x),?_⟩
    rw [r252_J_plane,neg_neg]
    exact hy.symm

def r252Support (D : R252RankData o a d) (X : R174Vector o) := r252Plane D (r252CoeffU D X) (r252CoeffV D X)

theorem r252_support_on_plane (D : R252RankData o a d) (x y : TreeR QStar) :
    r252Support D (r252Plane D x y) = r252Plane D x y := by
  have h1 : r252CoeffU D (r252Plane D x y) = x := by
    unfold r252CoeffU
    rw [omegaHaarCompletion_pair_comm o (r252Plane D x y) D.U]
    rw [show omegaHaarCompletion_pair o D.U (r252Plane D x y) = x * omegaHaarCompletion_pair o D.U D.U from
      omegaHaarSpectralPlane_pair_left o a d D.r D.U x y]
    rw [mul_left_comm,D.invEnergy,mul_one]
  have h2 : r252CoeffV D (r252Plane D x y) = y := by
    unfold r252CoeffV
    rw [omegaHaarCompletion_pair_comm o (r252Plane D x y) (r252V D)]
    rw [show omegaHaarCompletion_pair o (r252V D) (r252Plane D x y) = y * omegaHaarCompletion_pair o D.U D.U from
      omegaHaarSpectralPlane_pair_right o a d D.r D.l D.U D.mode D.norm x y]
    rw [mul_left_comm,D.invEnergy,mul_one]
  unfold r252Support
  rw [h1,h2]

theorem r252_support_idem (D : R252RankData o a d) (X : R174Vector o) :
    r252Support D (r252Support D X) = r252Support D X := r252_support_on_plane D _ _

theorem r252_support_selfAdjoint (D : R252RankData o a d) (X Y : R174Vector o) :
    omegaHaarCompletion_pair o (r252Support D X) Y = omegaHaarCompletion_pair o X (r252Support D Y) := by
  unfold r252Support r252Plane omegaHaarSpectralPlane r252CoeffU r252CoeffV
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm o D.U Y,omegaHaarCompletion_pair_comm o (r252V D) Y,
    mul_right_comm D.kappa (omegaHaarCompletion_pair o X D.U),
    mul_right_comm D.kappa (omegaHaarCompletion_pair o X (r252V D))]

theorem r252_J_square (D : R252RankData o a d) (X : R174Vector o) :
    r252J D (r252J D X) = omegaHaarCompletion_neg o (r252Support D X) := by
  refine (congrArg (r252J D) (r252_J_formula D X)).trans ?_
  refine (r252_J_plane D _ _).trans ?_
  exact (omegaHaarSpectralPlane_neg o a d D.r D.U _ _).symm

theorem r252_J_support (D : R252RankData o a d) (X : R174Vector o) : r252J D (r252Support D X) = r252J D X :=
  (r252_J_plane D _ _).trans (r252_J_formula D X).symm

theorem r252_support_J (D : R252RankData o a d) (X : R174Vector o) : r252Support D (r252J D X) = r252J D X := by
  rw [r252_J_formula]
  exact r252_support_on_plane D _ _

theorem r252_J_cube (D : R252RankData o a d) (X : R174Vector o) :
    r252J D (r252J D (r252J D X)) = omegaHaarCompletion_neg o (r252J D X) := by
  rw [r252_J_square D (r252J D X),r252_support_J]

theorem r252_C_from_J (D : R252RankData o a d) (X : R174Vector o) :
    omegaHaarCompletion_commutator o a d X = omegaHaarCompletion_scale o (D.r*((𝟙 + -D.l)*D.l)) (r252J D X) := by
  unfold r252J omegaHaarSpectralComplex
  rw [omegaHaarCompletion_scale_mul,mul_right_comm,D.norm,omegaHaarCompletion_scale_one]

theorem r252_C_image (D : R252RankData o a d) (Y : R174Vector o) :
    (∃ X : R174Vector o, omegaHaarCompletion_commutator o a d X = Y) ↔ ∃ x y : TreeR QStar, Y = r252Plane D x y := by
  constructor
  · rintro ⟨X,hX⟩
    let t := D.r*((𝟙 + -D.l)*D.l)
    refine ⟨t*(-r252CoeffV D X),t*r252CoeffU D X,?_⟩
    refine hX.symm.trans ((r252_C_from_J D X).trans ?_)
    rw [r252_J_formula]
    unfold r252Plane omegaHaarSpectralPlane
    rw [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
  · intro h
    obtain ⟨X,hX⟩ := (r252_J_image D Y).mpr h
    refine ⟨omegaHaarCompletion_scale o D.r X,?_⟩
    refine (omegaHaarSkewOperator_scale o (omegaHaarCompletion_commutator o a d) (omegaHaarSkewOperator_commutator o a d) X D.r).trans ?_
    exact hX

end
end LocalStar.Rootless
