import LocalStar.PolyIdentity
import Rootless_Global.G564HaarReversibleResponseStep
import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_SpectralProjectors
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R230_P55_COMMUTATOR.R230C_KernelReduction
import RESEARCH_R231_GLOBAL_COMPLEX_SPECTRUM.R231_GlobalComplexSpectrum

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r234_cert_cancel_sub : polyCheck ((PE.var TreeN.zero)+(-((PE.var TreeN.zero)+(-(PE.var (TreeN.succ TreeN.zero)))))) (PE.var (TreeN.succ TreeN.zero)) = true := by decide +kernel
private theorem r234_alg_cancel_sub (x y : TreeR QStar) : (x+(-(x+(-y)))) = y :=
  polyCheck_sound (ρ := lookup [x,y]) r234_cert_cancel_sub

private theorem r234_cert_cancel_add : polyCheck (((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.var (TreeN.succ TreeN.zero)))) (PE.var TreeN.zero) = true := by decide +kernel
private theorem r234_alg_cancel_add (x y : TreeR QStar) : ((x+y)+(-y)) = x :=
  polyCheck_sound (ρ := lookup [x,y]) r234_cert_cancel_add

private theorem r234_cert_qv : polyCheck ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(-(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) (((-(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.one+(-(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem r234_alg_qv (d l u v : TreeR QStar) : (v+(-((d*u)+(l*v)))) = (((-d)*u)+((𝟙+(-l))*v)) :=
  polyCheck_sound (ρ := lookup [d,l,u,v]) r234_cert_qv

private theorem r234_cert_qplane : polyCheck (((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.one+(-(PE.var TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) (((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.one+(-(PE.var TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r234_alg_qplane (l d x y u v : TreeR QStar) : ((x*((l*u)+((-d)*v)))+(y*(((-d)*u)+((𝟙+(-l))*v)))) = ((((l*x)+((-d)*y))*u)+((((-d)*x)+((𝟙+(-l))*y))*v)) :=
  polyCheck_sound (ρ := lookup [l,d,x,y,u,v]) r234_cert_qplane

private theorem r234_cert_tplane : polyCheck ((((PE.one+PE.one)*(PE.one+PE.one))*((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((-((PE.one+PE.one)*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+((-((PE.one+PE.one)*(((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.one+(-(PE.var TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))) (((((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-(((PE.one+PE.one)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(((((PE.one+PE.one)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r234_alg_tplane (l d x y u v : TreeR QStar) : ((((𝟙+𝟙)*(𝟙+𝟙))*(((l*x)+((-d)*y))*u))+((-((𝟙+𝟙)*(x*u)))+((-((𝟙+𝟙)*((((l*x)+((-d)*y))*u)+((((-d)*x)+((𝟙+(-l))*y))*v))))+((x*u)+(y*v))))) = (((((((𝟙+𝟙)*l)+(-𝟙))*x)+(-(((𝟙+𝟙)*d)*y)))*u)+(((((𝟙+𝟙)*d)*x)+((((𝟙+𝟙)*l)+(-𝟙))*y))*v)) :=
  polyCheck_sound (ρ := lookup [l,d,x,y,u,v]) r234_cert_tplane

private theorem r234_cert_unit : polyCheck (((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one)))+(((PE.one+PE.one)*(PE.var (TreeN.succ TreeN.zero)))*((PE.one+PE.one)*(PE.var (TreeN.succ TreeN.zero))))) (PE.one+(((PE.one+PE.one)*(PE.one+PE.one))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))+(-((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))))) = true := by decide +kernel
private theorem r234_alg_unit (l d : TreeR QStar) : (((((𝟙+𝟙)*l)+(-𝟙))*(((𝟙+𝟙)*l)+(-𝟙)))+(((𝟙+𝟙)*d)*((𝟙+𝟙)*d))) = (𝟙+(((𝟙+𝟙)*(𝟙+𝟙))*((d*d)+(-((𝟙+(-l))*l))))) :=
  polyCheck_sound (ρ := lookup [l,d]) r234_cert_unit

private theorem r234_cert_quadratic : polyCheck (((((((PE.var TreeN.zero)*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-((PE.var (TreeN.succ TreeN.zero))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((((PE.var (TreeN.succ TreeN.zero))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+((PE.var TreeN.zero)*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-(((PE.one+PE.one)*(PE.var TreeN.zero))*(((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))+(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) ((PE.one+(-(((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) = true := by decide +kernel
private theorem r234_alg_quadratic (a b x y u v : TreeR QStar) : ((((((a*((a*x)+(-(b*y))))+(-(b*((b*x)+(a*y)))))*u)+(((b*((a*x)+(-(b*y))))+(a*((b*x)+(a*y))))*v))+(-(((𝟙+𝟙)*a)*((((a*x)+(-(b*y)))*u)+(((b*x)+(a*y))*v)))))+((x*u)+(y*v))) = ((𝟙+(-((a*a)+(b*b))))*((x*u)+(y*v))) :=
  polyCheck_sound (ρ := lookup [a,b,x,y,u,v]) r234_cert_quadratic

private theorem r234_cert_difference_plane : polyCheck ((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) ((((PE.var TreeN.zero)+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r234_alg_difference_plane (x y s t u v : TreeR QStar) : (((x*u)+(y*v))+(-((s*u)+(t*v)))) = (((x+(-s))*u)+((y+(-t))*v)) :=
  polyCheck_sound (ρ := lookup [x,y,s,t,u,v]) r234_cert_difference_plane

private theorem r234_cert_difference_add : polyCheck (((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero)))+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) (((PE.var TreeN.zero)+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem r234_alg_difference_add (x y s t : TreeR QStar) : ((x+y)+(-(s+t))) = ((x+(-s))+(y+(-t))) :=
  polyCheck_sound (ρ := lookup [x,y,s,t]) r234_cert_difference_add

private theorem r234_cert_decomp : polyCheck ((PE.var (TreeN.succ TreeN.zero))+((PE.var TreeN.zero)+(-(PE.var (TreeN.succ TreeN.zero))))) (PE.var TreeN.zero) = true := by decide +kernel
private theorem r234_alg_decomp (x y : TreeR QStar) : (y+(x+(-y))) = x :=
  polyCheck_sound (ρ := lookup [x,y]) r234_cert_decomp

private theorem r234_cert_minus_eig : polyCheck ((PE.var TreeN.zero)*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-(PE.var (TreeN.succ TreeN.zero))))) (-((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem r234_alg_minus_eig (h x y : TreeR QStar) : (h*(y+(-x))) = (-(h*(x+(-y)))) :=
  polyCheck_sound (ρ := lookup [h,x,y]) r234_cert_minus_eig

private theorem r234_cert_half_sum : polyCheck (((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))) ((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r234_alg_half_sum (h x y : TreeR QStar) : ((h*(x+y))+(h*(x+(-y)))) = (h*(x+x)) :=
  polyCheck_sound (ρ := lookup [h,x,y]) r234_cert_half_sum



abbrev r234T (o : OmegaNode TreeN.zero) :=
  omegaHaarCompletion_responseStep o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)

abbrev r234Reverse (o : OmegaNode TreeN.zero) :=
  omegaHaarCompletion_responseStep o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o)

abbrev r234D := r230InverseNormalizer
abbrev r234Cos : TreeR QStar := omegaRealTwo*r229L + -𝟙
abbrev r234Sin : TreeR QStar := omegaRealTwo*r234D
abbrev r234Half : TreeR QStar := TreeR.ofQ (eps (K := QStar) TreeN.one)

theorem r234_arity_order (o : OmegaNode TreeN.zero) :
    TreeN.PathLT (omegaHaarWitnessBinaryIndex o).b (omegaHaarWitnessTernaryIndex o).b :=
  TreeN.zero_lt_succ TreeN.zero

theorem r234_anchor_child (o : OmegaNode TreeN.zero) :
    (omegaHaarWitnessTernaryIndex o).root = omegaStep TreeN.zero (omegaHaarWitnessBinaryIndex o).root TreeN.zero := rfl

theorem r234_incomparable (o : OmegaNode TreeN.zero) :
    ¬ OmegaHaarAnchorLE (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) ∧
    ¬ OmegaHaarAnchorLE (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) := by
  constructor
  · intro h
    apply omegaHaarCompletion_binaryTernary_commutator_nonzero o
    apply (omegaHaarCompletion_difference_zero_iff o _ _).mpr
    exact ((omegaHaarCompletion_difference_zero_iff o _ _).mp
      (omegaHaarCompletion_commutator_nested_zero o _ _ h (omegaHaarTernaryCommutatorWitness o))).symm
  · intro h
    exact omegaHaarCompletion_binaryTernary_commutator_nonzero o
      (omegaHaarCompletion_commutator_nested_zero o _ _ h (omegaHaarTernaryCommutatorWitness o))

theorem r234_response_antisym (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    omegaHaarCompletion_difference o (r234T o X) (r234Reverse o X) =
      omegaHaarCompletion_scale o ((omegaRealTwo*omegaRealTwo)*r234D) (r230J o X) := by
  refine (omegaHaarCompletion_responseStep_antisym o _ _ X).trans ?_
  refine (congrArg (omegaHaarCompletion_scale o (omegaRealTwo*omegaRealTwo)) (r230_C_from_J o X)).trans ?_
  rw [omegaHaarCompletion_scale_mul]

theorem r234_reverse_kernel (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r234T o X = r234Reverse o X := by
  apply (omegaHaarCompletion_responseStep_reverse_eq_iff o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) X).mpr
  change r230C o X = omegaHaarCompletion_zero o
  rw [r230_C_from_J,h,omegaHaarCompletion_scale_zeroVector]

theorem r234_square_kernel (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r234T o (r234T o X) = X :=
  (congrArg (r234T o) (r234_reverse_kernel o X h)).trans
    (omegaHaarCompletion_responseStep_inverse o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) X)

theorem r234_T_add (o : OmegaNode TreeN.zero) (X Y : R174Vector o) :
    r234T o (omegaHaarCompletion_add o X Y) = omegaHaarCompletion_add o (r234T o X) (r234T o Y) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r234T
  rw [omegaHaarCompletion_pair_add_right,
    ← omegaHaarCompletion_responseStep_reverseAdjoint o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) C (omegaHaarCompletion_add o X Y),
    omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_responseStep_reverseAdjoint o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) C X,
    omegaHaarCompletion_responseStep_reverseAdjoint o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) C Y]

theorem r234_T_scale (o : OmegaNode TreeN.zero) (X : R174Vector o) (r : TreeR QStar) :
    r234T o (omegaHaarCompletion_scale o r X) = omegaHaarCompletion_scale o r (r234T o X) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r234T
  rw [omegaHaarCompletion_pair_scale_right,
    ← omegaHaarCompletion_responseStep_reverseAdjoint o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) C (omegaHaarCompletion_scale o r X),
    omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_responseStep_reverseAdjoint o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) C X]

theorem r234_T_difference (o : OmegaNode TreeN.zero) (X Y : R174Vector o) :
    r234T o (omegaHaarCompletion_difference o X Y) = omegaHaarCompletion_difference o (r234T o X) (r234T o Y) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  unfold r234T
  rw [omegaHaarCompletion_pair_difference_right,
    ← omegaHaarCompletion_responseStep_reverseAdjoint o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) C (omegaHaarCompletion_difference o X Y),
    omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_responseStep_reverseAdjoint o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) C X,
    omegaHaarCompletion_responseStep_reverseAdjoint o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) C Y]

theorem r234_reflection_kernel (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (X : R174Vector o)
    (hX : r230J o X = omegaHaarCompletion_zero o)
    (hP : r230J o (omegaHaarCompletion_reminimize o a X) = omegaHaarCompletion_zero o) :
    r230J o (omegaHaarCompletion_reflection o a X) = omegaHaarCompletion_zero o := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarSkewOperator_difference o _ (r230_J_skew o),r230_J_scale,hP,hX,omegaHaarCompletion_scale_zeroVector]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem r234_T_kernel (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r230J o (r234T o X) = omegaHaarCompletion_zero o := by
  have hQ := r234_reflection_kernel o (omegaHaarWitnessTernaryIndex o) X h (r230C_Q_kernel_invariant o X h)
  exact r234_reflection_kernel o (omegaHaarWitnessBinaryIndex o) _ hQ (r230C_P_kernel_invariant o _ hQ)

theorem r234_QW (o : OmegaNode TreeN.zero) :
    r230Q o (r229Witness o) = r230Plane o r229L (-r234D) := by
  have hpq : r230P o (r230Q o (r229Witness o)) = omegaHaarCompletion_scale o r229L (r229Witness o) :=
    omegaHaarAngleMode_product o _ _ _ _ (r96E_P55 o).1
  have h := r230_C_from_J o (r229Witness o)
  change omegaHaarCompletion_difference o (r230P o (r230Q o (r229Witness o)))
    (r230Q o (r230P o (r229Witness o))) = omegaHaarCompletion_scale o r234D (r230V o) at h
  rw [r230_P_W,hpq] at h
  apply omegaHaarCompletion_pair_ext o
  intro Y
  have e := congrArg (omegaHaarCompletion_pair o Y) h
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right] at e
  have k := congrArg (fun t : TreeR QStar => r229L*omegaHaarCompletion_pair o Y (r229Witness o) + -t) e
  change r229L*omegaHaarCompletion_pair o Y (r229Witness o) +
    -(r229L*omegaHaarCompletion_pair o Y (r229Witness o) + -omegaHaarCompletion_pair o Y (r230Q o (r229Witness o))) =
    r229L*omegaHaarCompletion_pair o Y (r229Witness o) + -(r234D*omegaHaarCompletion_pair o Y (r230V o)) at k
  rw [r234_alg_cancel_sub] at k
  change _ = omegaHaarCompletion_pair o Y (r169Frame o (r229Witness o) (r230V o) r229L (-r234D))
  rw [r169Frame_pair_right,neg_mul]
  exact k

theorem r234_QV (o : OmegaNode TreeN.zero) :
    r230Q o (r230V o) = r230Plane o (-r234D) (𝟙 + -r229L) := by
  have h := r230_J_offdiagonal_Q o (r229Witness o)
  change r230V o = omegaHaarCompletion_add o (r230Q o (r230V o)) (r230J o (r230Q o (r229Witness o))) at h
  rw [r234_QW,r230_J_plane,neg_neg] at h
  apply omegaHaarCompletion_pair_ext o
  intro Y
  have e := congrArg (omegaHaarCompletion_pair o Y) h
  change omegaHaarCompletion_pair o Y (r230V o) = omegaHaarCompletion_pair o Y
    (omegaHaarCompletion_add o (r230Q o (r230V o)) (r169Frame o (r229Witness o) (r230V o) r234D r229L)) at e
  rw [omegaHaarCompletion_pair_add_right,r169Frame_pair_right] at e
  have k := congrArg (fun t : TreeR QStar => t + -(r234D*omegaHaarCompletion_pair o Y (r229Witness o) + r229L*omegaHaarCompletion_pair o Y (r230V o))) e
  change omegaHaarCompletion_pair o Y (r230V o) + -(r234D*omegaHaarCompletion_pair o Y (r229Witness o) + r229L*omegaHaarCompletion_pair o Y (r230V o)) =
    (omegaHaarCompletion_pair o Y (r230Q o (r230V o)) + (r234D*omegaHaarCompletion_pair o Y (r229Witness o) + r229L*omegaHaarCompletion_pair o Y (r230V o))) +
    -(r234D*omegaHaarCompletion_pair o Y (r229Witness o) + r229L*omegaHaarCompletion_pair o Y (r230V o)) at k
  rw [r234_alg_cancel_add] at k
  change _ = omegaHaarCompletion_pair o Y (r169Frame o (r229Witness o) (r230V o) (-r234D) (𝟙 + -r229L))
  rw [r169Frame_pair_right]
  exact k.symm.trans (r234_alg_qv _ _ _ _)

theorem r234_P_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r230P o (r230Plane o x y) = omegaHaarCompletion_scale o x (r229Witness o) := by
  change r230P o (omegaHaarCompletion_add o (omegaHaarCompletion_scale o x (r229Witness o)) (omegaHaarCompletion_scale o y (r230V o))) = _
  have e1 : r230P o (omegaHaarCompletion_add o (omegaHaarCompletion_scale o x (r229Witness o)) (omegaHaarCompletion_scale o y (r230V o))) =
      omegaHaarCompletion_add o (omegaHaarCompletion_scale o x (r230P o (r229Witness o)))
        (omegaHaarCompletion_scale o y (r230P o (r230V o))) := by
    unfold r230P
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
  rw [e1,r230_P_W,r230_P_V,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem r234_Q_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r230Q o (r230Plane o x y) = r230Plane o (r229L*x+(-r234D)*y) ((-r234D)*x+(𝟙 + -r229L)*y) := by
  change r230Q o (omegaHaarCompletion_add o (omegaHaarCompletion_scale o x (r229Witness o)) (omegaHaarCompletion_scale o y (r230V o))) = _
  have e1 : r230Q o (omegaHaarCompletion_add o (omegaHaarCompletion_scale o x (r229Witness o)) (omegaHaarCompletion_scale o y (r230V o))) =
      omegaHaarCompletion_add o (omegaHaarCompletion_scale o x (r230Q o (r229Witness o)))
        (omegaHaarCompletion_scale o y (r230Q o (r230V o))) := by
    unfold r230Q
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
  rw [e1,r234_QW,r234_QV]
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [r230Plane,omegaHaarSpectralPlane,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r234_alg_qplane _ _ _ _ _ _

theorem r234_T_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r234T o (r230Plane o x y) = r230Plane o (r234Cos*x + -(r234Sin*y)) (r234Sin*x+r234Cos*y) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  refine (omegaHaarCompletion_responseStep_pair_expand o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) C (r230Plane o x y)).trans ?_
  change (omegaRealTwo*omegaRealTwo)*omegaHaarCompletion_pair o C (r230P o (r230Q o (r230Plane o x y))) +
    (-(omegaRealTwo*omegaHaarCompletion_pair o C (r230P o (r230Plane o x y))) +
      (-(omegaRealTwo*omegaHaarCompletion_pair o C (r230Q o (r230Plane o x y))) + omegaHaarCompletion_pair o C (r230Plane o x y))) = _
  rw [r234_Q_plane o x y,r234_P_plane o (r229L*x+(-r234D)*y) ((-r234D)*x+(𝟙 + -r229L)*y),r234_P_plane o x y]
  simp only [r230Plane,omegaHaarSpectralPlane,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r234_alg_tplane _ _ _ _ _ _

theorem r234_inverse_square : r234D*r234D = (𝟙 + -r229L)*r229L := by
  calc
    _ = r234D*(r162SevenNormalizer*((𝟙 + -r229L)*r229L)) := rfl
    _ = (r234D*r162SevenNormalizer)*((𝟙 + -r229L)*r229L) := (mul_assoc _ _ _).symm
    _ = _ := by rw [r230_inverse_normalizer,one_mul]

theorem r234_rotation_unit : r234Cos*r234Cos+r234Sin*r234Sin = 𝟙 := by
  refine (r234_alg_unit r229L r234D).trans ?_
  rw [r234_inverse_square,add_neg_cancel,mul_zero,add_zero]

def r234F (o : OmegaNode TreeN.zero) (X : R174Vector o) : R174Vector o :=
  omegaHaarCompletion_add o (omegaHaarCompletion_difference o (r234T o (r234T o X))
    (omegaHaarCompletion_scale o (omegaRealTwo*r234Cos) (r234T o X))) X

def r234G (o : OmegaNode TreeN.zero) (X : R174Vector o) : R174Vector o :=
  omegaHaarCompletion_difference o (r234T o (r234T o X)) X

theorem r234_F_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r234F o (r230Plane o x y) = omegaHaarCompletion_zero o := by
  unfold r234F
  rw [r234_T_plane,r234_T_plane]
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [r230Plane,omegaHaarSpectralPlane,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right]
  refine (r234_alg_quadratic r234Cos r234Sin x y _ _).trans ?_
  rw [r234_rotation_unit,add_neg_cancel,zero_mul]

theorem r234_G_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r234G o (r230Plane o x y) = r230Plane o
      (r234Cos*(r234Cos*x + -(r234Sin*y)) + -(r234Sin*(r234Sin*x+r234Cos*y)) + -x)
      (r234Sin*(r234Cos*x + -(r234Sin*y)) + r234Cos*(r234Sin*x+r234Cos*y) + -y) := by
  unfold r234G
  rw [r234_T_plane,r234_T_plane]
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [r230Plane,omegaHaarSpectralPlane,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  exact r234_alg_difference_plane _ _ _ _ _ _

theorem r234_G_add (o : OmegaNode TreeN.zero) (X Y : R174Vector o) :
    r234G o (omegaHaarCompletion_add o X Y) = omegaHaarCompletion_add o (r234G o X) (r234G o Y) := by
  unfold r234G
  rw [r234_T_add,r234_T_add]
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  exact r234_alg_difference_add _ _ _ _

theorem r234_G_kernel (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r234G o X = omegaHaarCompletion_zero o :=
  (omegaHaarCompletion_difference_zero_iff o _ _).mpr (r234_square_kernel o X h)

theorem r234_decomp (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    omegaHaarCompletion_add o (r230Support o X) (r231Residual o X) = X := by
  unfold r231Residual
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
  exact r234_alg_decomp _ _

theorem r234_response_annihilator (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    r234F o (r234G o X) = omegaHaarCompletion_zero o := by
  have h := congrArg (r234G o) (r234_decomp o X)
  change r234G o (omegaHaarCompletion_add o (r230Support o X) (r231Residual o X)) = r234G o X at h
  rw [r234_G_add,r234_G_kernel o _ (r231_residual_J_zero o X),omegaHaarCompletion_add_zero] at h
  change r234G o (r230Plane o (r229MiddleCoefficient o X) (r230SecondCoefficient o X)) = r234G o X at h
  rw [← h,r234_G_plane]
  exact r234_F_plane o _ _

def r234KernelPlus (o : OmegaNode TreeN.zero) (X : R174Vector o) : R174Vector o :=
  omegaHaarCompletion_scale o r234Half (omegaHaarCompletion_add o X (r234T o X))

def r234KernelMinus (o : OmegaNode TreeN.zero) (X : R174Vector o) : R174Vector o :=
  omegaHaarCompletion_scale o r234Half (omegaHaarCompletion_difference o X (r234T o X))

theorem r234_kernel_plus_eigen (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r234T o (r234KernelPlus o X) = r234KernelPlus o X := by
  unfold r234KernelPlus
  rw [r234_T_scale,r234_T_add,r234_square_kernel o X h,omegaHaarCompletion_add_comm o (r234T o X) X]

theorem r234_kernel_minus_eigen (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) :
    r234T o (r234KernelMinus o X) = omegaHaarCompletion_neg o (r234KernelMinus o X) := by
  unfold r234KernelMinus
  rw [r234_T_scale,r234_T_difference,r234_square_kernel o X h]
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right]
  exact r234_alg_minus_eig _ _ _

theorem r234_kernel_parts_sum (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    omegaHaarCompletion_add o (r234KernelPlus o X) (r234KernelMinus o X) = X := by
  unfold r234KernelPlus r234KernelMinus
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  exact (r234_alg_half_sum _ _ _).trans (r166Half_double _)

theorem r234_kernel_parts_orthogonal (o : OmegaNode TreeN.zero) (X Y : R174Vector o)
    (hX : r230J o X = omegaHaarCompletion_zero o) (hY : r230J o Y = omegaHaarCompletion_zero o) :
    omegaHaarCompletion_pair o (r234KernelPlus o X) (r234KernelMinus o Y) = 𝟘 := by
  have h := omegaHaarCompletion_responseStep_pair o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
    (r234KernelPlus o X) (r234KernelMinus o Y)
  change omegaHaarCompletion_pair o (r234T o (r234KernelPlus o X)) (r234T o (r234KernelMinus o Y)) = _ at h
  rw [r234_kernel_plus_eigen o X hX,r234_kernel_minus_eigen o Y hY,omegaHaarCompletion_pair_neg_right] at h
  let z := omegaHaarCompletion_pair o (r234KernelPlus o X) (r234KernelMinus o Y)
  have hz : z+z = 𝟘 := (congrArg (fun t => z+t) h.symm).trans (add_neg_cancel z)
  have he := congrArg (fun t : TreeR QStar => r234Half*t) hz
  rw [r166Half_double,mul_zero] at he
  exact he

theorem r234_plus_kernel (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r230J o (r234KernelPlus o X) = omegaHaarCompletion_zero o := by
  unfold r234KernelPlus
  rw [r230_J_scale,r230_J_add,h,r234_T_kernel o X h,omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_zeroVector]

theorem r234_minus_kernel (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r230J o (r234KernelMinus o X) = omegaHaarCompletion_zero o := by
  unfold r234KernelMinus
  rw [r230_J_scale,omegaHaarSkewOperator_difference o _ (r230_J_skew o),h,r234_T_kernel o X h]
  have hz := (omegaHaarCompletion_difference_zero_iff o (omegaHaarCompletion_zero o) (omegaHaarCompletion_zero o)).mpr rfl
  rw [hz,omegaHaarCompletion_scale_zeroVector]

theorem r234_plus_fixed (o : OmegaNode TreeN.zero) (X : R174Vector o) (h : r234T o X = X) : r234KernelPlus o X = X := by
  unfold r234KernelPlus
  rw [h]
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,r166Half_double]

theorem r234_minus_fixed (o : OmegaNode TreeN.zero) (X : R174Vector o) (h : r234T o X = omegaHaarCompletion_neg o X) : r234KernelMinus o X = X := by
  unfold r234KernelMinus
  rw [h]
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,neg_neg,r166Half_double]

theorem r234_kernel_plus_idem (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r234KernelPlus o (r234KernelPlus o X) = r234KernelPlus o X :=
  r234_plus_fixed o _ (r234_kernel_plus_eigen o X h)

theorem r234_kernel_minus_idem (o : OmegaNode TreeN.zero) (X : R174Vector o)
    (h : r230J o X = omegaHaarCompletion_zero o) : r234KernelMinus o (r234KernelMinus o X) = r234KernelMinus o X :=
  r234_minus_fixed o _ (r234_kernel_minus_eigen o X h)


theorem r234_reflection_fixed (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (X : R174Vector o)
    (h : omegaHaarCompletion_reminimize o a X = X) : omegaHaarCompletion_reflection o a X = X := by
  unfold omegaHaarCompletion_reflection
  rw [h]
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem r234_reflection_zero_mode (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (X : R174Vector o)
    (h : omegaHaarCompletion_reminimize o a X = omegaHaarCompletion_zero o) : omegaHaarCompletion_reflection o a X = omegaHaarCompletion_neg o X := by
  unfold omegaHaarCompletion_reflection omegaHaarCompletion_difference
  rw [h,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem r234_T_plus_witness (o : OmegaNode TreeN.zero) :
    r234T o (r227BranchVector o TreeN.zero) = r227BranchVector o TreeN.zero := by
  unfold r234T omegaHaarCompletion_responseStep
  rw [r234_reflection_fixed o _ _ (r227_common_branch_ternary_fixed o)]
  exact r234_reflection_fixed o _ _ (r227_angle_mode_one o).1.1

theorem r234_T_minus_witness (o : OmegaNode TreeN.zero) :
    r234T o (r227BranchVector o TreeN.one) = omegaHaarCompletion_neg o (r227BranchVector o TreeN.one) := by
  unfold r234T omegaHaarCompletion_responseStep
  rw [r234_reflection_zero_mode o _ _ (r227_other_branch_ternary_zero o)]
  apply r234_reflection_fixed
  rw [omegaHaarCompletion_reminimize_neg,(r227_angle_mode_zero o).1.1]

theorem r234_twice_lambda : omegaRealTwo*r229L = TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one)) := by
  rw [omegaRealTwo_mul_eq_add]
  change TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one))) +
    TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one))) = _
  rw [← TreeR.ofQ_add,eps_succ_add]

theorem r234_cos_dyadic : r234Cos = TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one) + -𝟙) := by
  unfold r234Cos
  rw [r234_twice_lambda,← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add]

theorem r234_inverse_explicit : r234D = TreeR.ofQ (inv r162EightQ)*r162SqrtSevenReal := by
  have h : (TreeR.ofQ (inv r162EightQ)*r162SqrtSevenReal)*r162SevenNormalizer = 𝟙 := by
    unfold r162SevenNormalizer
    calc
      _ = (TreeR.ofQ (inv r162EightQ)*TreeR.ofQ r162EightQ)*(r162SqrtSevenReal*r162SqrtSevenInverse) := by
        simp only [mul_assoc,mul_comm,mul_left_comm]
      _ = _ := by rw [← TreeR.ofQ_mul,LocalStar.inv_mul_self (LocalStar.ne_zero_of_pos r162EightQ_pos),TreeR.ofQ_one,r162SqrtSevenInverse_right,one_mul]
  have he := congrArg (fun t : TreeR QStar => t*r234D) h
  rw [mul_assoc,mul_comm r162SevenNormalizer r234D,r230_inverse_normalizer,mul_one,one_mul] at he
  exact he.symm

theorem r234_sin_explicit : r234Sin = TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one))*r162SqrtSevenReal := by
  unfold r234Sin
  rw [r234_inverse_explicit,← r163BinaryLambda_rational,← mul_assoc,r234_twice_lambda]

theorem r234_sin_pos : (𝟘 : TreeR QStar) < r234Sin := by
  rw [r234_sin_explicit]
  exact TreeR.mul_pos (TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) (TreeN.succ TreeN.one))) r162SqrtSevenReal_pos

theorem r234_T_zero (o : OmegaNode TreeN.zero) : r234T o (omegaHaarCompletion_zero o) = omegaHaarCompletion_zero o := by
  have h := r234_T_scale o (omegaHaarCompletion_zero o) 𝟘
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h
  exact h

end LocalStar.Rootless
