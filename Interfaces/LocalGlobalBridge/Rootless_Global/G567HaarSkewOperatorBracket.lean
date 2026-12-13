import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def OmegaHaarSkewOperator (p : OmegaNode TreeN.zero)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  ∀ A B, omegaHaarCompletion_pair p (F A) B = -omegaHaarCompletion_pair p A (F B)

def omegaHaarOperatorBracket (p : OmegaNode TreeN.zero)
    (F G : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (A : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_difference p (F (G A)) (G (F A))

theorem omegaHaarSkewOperator_pair_right (p : OmegaNode TreeN.zero)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarSkewOperator p F) (C A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p C (F A) = -omegaHaarCompletion_pair p (F C) A := by
  rw [omegaHaarCompletion_pair_comm p C (F A),h A C,omegaHaarCompletion_pair_comm p A (F C)]

theorem omegaHaarSkewOperator_add (p : OmegaNode TreeN.zero)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarSkewOperator p F) (A B : OmegaHaarNamedEnergyCompletion p) :
    F (omegaHaarCompletion_add p A B) = omegaHaarCompletion_add p (F A) (F B) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarSkewOperator_pair_right p F h C (omegaHaarCompletion_add p A B),
    omegaHaarCompletion_pair_add_right p (F C) A B,neg_add,omegaHaarCompletion_pair_add_right,
    omegaHaarSkewOperator_pair_right p F h C A,omegaHaarSkewOperator_pair_right p F h C B]

theorem omegaHaarSkewOperator_difference (p : OmegaNode TreeN.zero)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarSkewOperator p F) (A B : OmegaHaarNamedEnergyCompletion p) :
    F (omegaHaarCompletion_difference p A B) = omegaHaarCompletion_difference p (F A) (F B) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarSkewOperator_pair_right p F h C (omegaHaarCompletion_difference p A B),
    omegaHaarCompletion_pair_difference_right p (F C) A B,omegaHaarCompletion_pair_difference_right p C (F A) (F B),
    omegaHaarSkewOperator_pair_right p F h C A,omegaHaarSkewOperator_pair_right p F h C B,neg_add]

theorem omegaHaarSkewOperator_scale (p : OmegaNode TreeN.zero)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarSkewOperator p F) (A : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    F (omegaHaarCompletion_scale p r A) = omegaHaarCompletion_scale p r (F A) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarSkewOperator_pair_right p F h C (omegaHaarCompletion_scale p r A),
    omegaHaarCompletion_pair_scale_right p (F C) A r,omegaHaarCompletion_pair_scale_right p C (F A) r,
    omegaHaarSkewOperator_pair_right p F h C A,mul_neg]

theorem omegaHaarSkewOperator_commutator (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    OmegaHaarSkewOperator p (omegaHaarCompletion_commutator p a d) :=
  omegaHaarCompletion_commutator_skew p a d

theorem omegaHaarSkewOperator_bracket (p : OmegaNode TreeN.zero)
    (F G : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hf : OmegaHaarSkewOperator p F) (hg : OmegaHaarSkewOperator p G) :
    OmegaHaarSkewOperator p (omegaHaarOperatorBracket p F G) := by
  intro A B
  unfold omegaHaarOperatorBracket
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    hf (G A) B,hg A (F B),hg (F A) B,hf A (G B),neg_neg,neg_neg]
  exact (CRing.neg_sub' _ _).symm

theorem omegaHaarScalar_jacobi_rearrange (x y z w : TreeR QStar) :
    (x + -y) + -(z + -w) = (x + -z) + (w + -y) := by
  rw [LocalStar.neg_sub_eq,add_comm w (-z),add_add_add_comm x (-y) (-z) w,add_comm (-y) w]

theorem omegaHaarScalar_jacobi (x y z w u v : TreeR QStar) :
    (((x + -y) + -(z + -w)) + ((z + -u) + -(v + -y))) +
      ((v + -w) + -(x + -u)) = 𝟘 := by
  rw [omegaHaarScalar_jacobi_rearrange x y z w,omegaHaarScalar_jacobi_rearrange z u v y,
    omegaHaarScalar_jacobi_rearrange v w x u,
    add_add_add_comm (x + -z) (w + -y) (z + -v) (y + -u),
    add_add_add_comm ((x + -z) + (z + -v)) ((w + -y) + (y + -u)) (v + -x) (u + -w),
    CRing.sub_add_sub x z v,CRing.sub_add_sub x v x,CRing.sub_add_sub w y u,CRing.sub_add_sub w u w,
    add_neg_cancel x,add_neg_cancel w,zero_add]

theorem omegaHaarOperatorBracket_nested_pair (p : OmegaNode TreeN.zero)
    (F G H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hf : OmegaHaarSkewOperator p F) (C A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p C (omegaHaarOperatorBracket p F (omegaHaarOperatorBracket p G H) A) =
      (omegaHaarCompletion_pair p C (F (G (H A))) + -omegaHaarCompletion_pair p C (F (H (G A)))) +
        -(omegaHaarCompletion_pair p C (G (H (F A))) + -omegaHaarCompletion_pair p C (H (G (F A)))) := by
  unfold omegaHaarOperatorBracket
  rw [omegaHaarSkewOperator_difference p F hf,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right p C (F (G (H A))) (F (H (G A))),
    omegaHaarCompletion_pair_difference_right p C (G (H (F A))) (H (G (F A)))]

theorem omegaHaarOperatorBracket_jacobi (p : OmegaNode TreeN.zero)
    (F G H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hf : OmegaHaarSkewOperator p F) (hg : OmegaHaarSkewOperator p G) (hh : OmegaHaarSkewOperator p H)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p
      (omegaHaarCompletion_add p (omegaHaarOperatorBracket p F (omegaHaarOperatorBracket p G H) A)
        (omegaHaarOperatorBracket p G (omegaHaarOperatorBracket p H F) A))
      (omegaHaarOperatorBracket p H (omegaHaarOperatorBracket p F G) A) = omegaHaarCompletion_zero p := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarOperatorBracket_nested_pair p F G H hf C A,
    omegaHaarOperatorBracket_nested_pair p G H F hg C A,
    omegaHaarOperatorBracket_nested_pair p H F G hh C A,
    omegaHaarCompletion_pair_zero_right]
  exact omegaHaarScalar_jacobi _ _ _ _ _ _

end Rootless
end LocalStar
