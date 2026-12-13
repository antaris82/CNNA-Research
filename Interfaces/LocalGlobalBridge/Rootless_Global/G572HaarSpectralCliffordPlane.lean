import Rootless_Global.G571HaarComplexSpectralFiber

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarSpectralPlane (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (x y : TreeR QStar) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_add p (omegaHaarCompletion_scale p x U)
    (omegaHaarCompletion_scale p y (omegaHaarSpectralComplex p a d r U))

theorem omegaHaarSpectralPlane_complex (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (x y : TreeR QStar) :
    omegaHaarSpectralComplex p a d r (omegaHaarSpectralPlane p a d r U x y) =
      omegaHaarSpectralPlane p a d r U (-y) x := by
  unfold omegaHaarSpectralPlane
  rw [omegaHaarSkewOperator_add p _ (omegaHaarSpectralComplex_skew p a d r),
    omegaHaarSkewOperator_scale p _ (omegaHaarSpectralComplex_skew p a d r),
    omegaHaarSkewOperator_scale p _ (omegaHaarSpectralComplex_skew p a d r),
    omegaHaarSpectralComplex_square p a d r l U h hr]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_neg_right,mul_neg,neg_mul,add_comm]

theorem omegaHaarSpectralPlane_reflection (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (x y : TreeR QStar) :
    omegaHaarCompletion_reflection p a (omegaHaarSpectralPlane p a d r U x y) =
      omegaHaarSpectralPlane p a d r U x (-y) := by
  unfold omegaHaarSpectralPlane
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← omegaHaarCompletion_reflection_selfAdjoint p a C,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_reflection_selfAdjoint p a C U,
    omegaHaarCompletion_reflection_selfAdjoint p a C (omegaHaarSpectralComplex p a d r U),
    omegaHaarAngleMode_reflection p a d l U h,omegaHaarSpectralComplex_reflection_mode p a d r l U h,
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,mul_neg,neg_mul]

def omegaHaarSpectralSecondReflection (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarSpectralComplex p a d r (omegaHaarCompletion_reflection p a U)

theorem omegaHaarSpectralPlane_second (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (x y : TreeR QStar) :
    omegaHaarSpectralSecondReflection p a d r (omegaHaarSpectralPlane p a d r U x y) =
      omegaHaarSpectralPlane p a d r U y x := by
  unfold omegaHaarSpectralSecondReflection
  rw [omegaHaarSpectralPlane_reflection p a d r l U h,omegaHaarSpectralPlane_complex p a d r l U h hr,neg_neg]

theorem omegaHaarSpectralPlane_second_involution (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (x y : TreeR QStar) :
    omegaHaarSpectralSecondReflection p a d r (omegaHaarSpectralSecondReflection p a d r (omegaHaarSpectralPlane p a d r U x y)) =
      omegaHaarSpectralPlane p a d r U x y := by
  rw [omegaHaarSpectralPlane_second p a d r l U h hr,omegaHaarSpectralPlane_second p a d r l U h hr]

theorem omegaHaarSpectralPlane_neg (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (x y : TreeR QStar) :
    omegaHaarCompletion_neg p (omegaHaarSpectralPlane p a d r U x y) =
      omegaHaarSpectralPlane p a d r U (-x) (-y) := by
  unfold omegaHaarSpectralPlane
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_add,neg_mul,neg_mul]

theorem omegaHaarSpectralPlane_complex_square (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (x y : TreeR QStar) :
    omegaHaarSpectralComplex p a d r (omegaHaarSpectralComplex p a d r (omegaHaarSpectralPlane p a d r U x y)) =
      omegaHaarCompletion_neg p (omegaHaarSpectralPlane p a d r U x y) := by
  rw [omegaHaarSpectralPlane_complex p a d r l U h hr,omegaHaarSpectralPlane_complex p a d r l U h hr,omegaHaarSpectralPlane_neg]

theorem omegaHaarSpectralPlane_clifford (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (x y : TreeR QStar) :
    omegaHaarSpectralSecondReflection p a d r (omegaHaarCompletion_reflection p a (omegaHaarSpectralPlane p a d r U x y)) =
      omegaHaarCompletion_neg p (omegaHaarCompletion_reflection p a (omegaHaarSpectralSecondReflection p a d r (omegaHaarSpectralPlane p a d r U x y))) := by
  rw [omegaHaarSpectralPlane_reflection p a d r l U h,omegaHaarSpectralPlane_second p a d r l U h hr,
    omegaHaarSpectralPlane_second p a d r l U h hr,omegaHaarSpectralPlane_reflection p a d r l U h,
    omegaHaarSpectralPlane_neg,neg_neg]

theorem omegaHaarSpectralPlane_pair_left (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (x y : TreeR QStar) :
    omegaHaarCompletion_pair p U (omegaHaarSpectralPlane p a d r U x y) = x * omegaHaarCompletion_pair p U U := by
  unfold omegaHaarSpectralPlane
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p U (omegaHaarSpectralComplex p a d r U),omegaHaarSpectralComplex_diagonal_zero,mul_zero,add_zero]

theorem omegaHaarSpectralPlane_pair_right (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (x y : TreeR QStar) :
    omegaHaarCompletion_pair p (omegaHaarSpectralComplex p a d r U) (omegaHaarSpectralPlane p a d r U x y) =
      y * omegaHaarCompletion_pair p U U := by
  unfold omegaHaarSpectralPlane
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarSpectralComplex_diagonal_zero,mul_zero,zero_add,
    omegaHaarSpectralComplex_pair_isometry p a d r U U (omegaHaarSpectralComplex_square p a d r l U h hr)]

theorem omegaHaarSpectralPlane_coordinates_injective (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙)
    (hne : U ≠ omegaHaarCompletion_zero p) (x y x' y' : TreeR QStar)
    (he : omegaHaarSpectralPlane p a d r U x y = omegaHaarSpectralPlane p a d r U x' y') : x = x' ∧ y = y' := by
  have hb : omegaHaarCompletion_pair p U U ≠ 𝟘 := fun hz => hne ((omegaHaarCompletion_pair_definite p U).mp hz)
  have hx := congrArg (omegaHaarCompletion_pair p U) he
  rw [omegaHaarSpectralPlane_pair_left,omegaHaarSpectralPlane_pair_left,
    mul_comm x (omegaHaarCompletion_pair p U U),mul_comm x' (omegaHaarCompletion_pair p U U)] at hx
  have hy := congrArg (omegaHaarCompletion_pair p (omegaHaarSpectralComplex p a d r U)) he
  rw [omegaHaarSpectralPlane_pair_right p a d r l U h hr,omegaHaarSpectralPlane_pair_right p a d r l U h hr,
    mul_comm y (omegaHaarCompletion_pair p U U),mul_comm y' (omegaHaarCompletion_pair p U U)] at hy
  exact ⟨TreeR.mul_left_cancel_of_ne hb hx,TreeR.mul_left_cancel_of_ne hb hy⟩

end Rootless
end LocalStar
