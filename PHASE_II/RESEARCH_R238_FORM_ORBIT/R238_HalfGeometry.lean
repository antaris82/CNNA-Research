import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_SpectralProjectors
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore
import RESEARCH_R237_GENESIS_DYNAMICS.R237_HalfStep

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r238_cert_q_x : polyCheck ((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) ((PE.var TreeN.zero)*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r238_alg_q_x (a b x y : TreeR QStar) : (((a*a)*x)+((-(a*b))*y)) = (a*((a*x)+(-(b*y)))) :=
  polyCheck_sound (ρ := lookup [a,b,x,y]) r238_cert_q_x

private theorem r238_cert_q_y : polyCheck (((-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) ((-(PE.var (TreeN.succ TreeN.zero)))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r238_alg_q_y (a b x y : TreeR QStar) : (((-(a*b))*x)+((b*b)*y)) = ((-b)*((a*x)+(-(b*y)))) :=
  polyCheck_sound (ρ := lookup [a,b,x,y]) r238_cert_q_y

private theorem r238_cert_line_real : polyCheck (((PE.var TreeN.zero)*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-((PE.var (TreeN.succ TreeN.zero))*((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))) ((((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r238_alg_line_real (a b r : TreeR QStar) : ((a*(a*r))+(-(b*((-b)*r)))) = (((a*a)+(b*b))*r) :=
  polyCheck_sound (ρ := lookup [a,b,r]) r238_cert_line_real

private theorem r238_cert_line_imag : polyCheck (((PE.var (TreeN.succ TreeN.zero))*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.var TreeN.zero)*((-(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) PE.zero = true := by decide +kernel
private theorem r238_alg_line_imag (a b r : TreeR QStar) : ((b*(a*r))+(a*((-b)*r))) = 𝟘 :=
  polyCheck_sound (ρ := lookup [a,b,r]) r238_cert_line_imag

abbrev r238HalfA := r237HalfCoord.1
abbrev r238HalfB := r237HalfCoord.2

theorem r238_half_a_square : r238HalfA*r238HalfA = r229L :=
  r84C_sqrtR_square _ r237_lambda_nonneg

theorem r238_half_b_square : r238HalfB*r238HalfB = 𝟙 + -r229L :=
  r84C_sqrtR_square _ r237_complement_nonneg

def r238QLine (o : OmegaNode TreeN.zero) (r : TreeR QStar) : R174Vector o :=
  r230Plane o (r238HalfA*r) ((-r238HalfB)*r)

theorem r238_Q_image_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r230Q o (r230Plane o x y) = r238QLine o (r238HalfA*x + -(r238HalfB*y)) := by
  refine (r234_Q_plane o x y).trans ?_
  unfold r238QLine
  have h1 := r238_alg_q_x r238HalfA r238HalfB x y
  have h2 := r238_alg_q_y r238HalfA r238HalfB x y
  rw [r238_half_a_square,r237_half_product] at h1
  rw [r237_half_product,r238_half_b_square] at h2
  rw [h1,h2]

theorem r238_Q_line_fixed (o : OmegaNode TreeN.zero) (r : TreeR QStar) :
    r230Q o (r238QLine o r) = r238QLine o r := by
  unfold r238QLine
  refine (r238_Q_image_plane o (r238HalfA*r) ((-r238HalfB)*r)).trans ?_
  have h := r238_alg_line_real r238HalfA r238HalfB r
  have hu : r238HalfA*r238HalfA+r238HalfB*r238HalfB = 𝟙 := r237_half_coord_unit
  rw [hu,one_mul] at h
  exact congrArg (r238QLine o) h

theorem r238_half_Q_line (o : OmegaNode TreeN.zero) (r : TreeR QStar) :
    r237HalfAction o (r238HalfA*r) ((-r238HalfB)*r) = r230Plane o r 𝟘 := by
  unfold r237HalfAction
  have h := r238_alg_line_real r238HalfA r238HalfB r
  have hu : r238HalfA*r238HalfA+r238HalfB*r238HalfB = 𝟙 := r237_half_coord_unit
  rw [hu,one_mul] at h
  rw [h,r238_alg_line_imag]

theorem r238_half_Q_P_intertwine (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r237HalfAction o (r229L*x+(-r234D)*y) ((-r234D)*x+(𝟙 + -r229L)*y) =
      r230P o (r237HalfAction o x y) := by
  have h1 := r238_alg_q_x r238HalfA r238HalfB x y
  have h2 := r238_alg_q_y r238HalfA r238HalfB x y
  rw [r238_half_a_square,r237_half_product] at h1
  rw [r237_half_product,r238_half_b_square] at h2
  refine ((congrArg (fun z => r237HalfAction o z ((-r234D)*x+(𝟙 + -r229L)*y)) h1).trans
    (congrArg (r237HalfAction o (r238HalfA*(r238HalfA*x + -(r238HalfB*y)))) h2)).trans ?_
  refine (r238_half_Q_line o _).trans ?_
  unfold r237HalfAction
  refine Eq.trans ?_ (r234_P_plane o _ _).symm
  change omegaHaarCompletion_add o
    (omegaHaarCompletion_scale o (r238HalfA*x + -(r238HalfB*y)) (r229Witness o))
    (omegaHaarCompletion_scale o 𝟘 (r230V o)) = _
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

end LocalStar.Rootless
