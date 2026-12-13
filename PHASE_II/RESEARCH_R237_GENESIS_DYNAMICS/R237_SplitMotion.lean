import Rootless_Global.G581HaarReflectionTwistedPair
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R230_P55_COMMUTATOR.R230_RotationBridge
import RESEARCH_R237_GENESIS_DYNAMICS.R237_DiscreteMotion

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r237_cert_boost_pair : polyCheck (((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(-((((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))) ((((PE.var TreeN.zero)*(PE.var TreeN.zero))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) = true := by decide +kernel
theorem r237_alg_boost_pair (a b x y u v : TreeR QStar) : ((((a*x)+(b*y))*((a*u)+(b*v)))+(-(((b*x)+(a*y))*((b*u)+(a*v))))) = (((a*a)+(-(b*b)))*((x*u)+(-(y*v)))) :=
  polyCheck_sound (ρ := lookup [a,b,x,y,u,v]) r237_cert_boost_pair

private theorem r237_cert_boost_comp_x : polyCheck (((PE.var TreeN.zero)*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var (TreeN.succ TreeN.zero))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) (((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r237_alg_boost_comp_x (a b c d x y : TreeR QStar) : ((a*((c*x)+(d*y)))+(b*((d*x)+(c*y)))) = ((((a*c)+(b*d))*x)+(((a*d)+(b*c))*y)) :=
  polyCheck_sound (ρ := lookup [a,b,c,d,x,y]) r237_cert_boost_comp_x

private theorem r237_cert_boost_comp_y : polyCheck (((PE.var (TreeN.succ TreeN.zero))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var TreeN.zero)*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) (((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem r237_alg_boost_comp_y (a b c d x y : TreeR QStar) : ((b*((c*x)+(d*y)))+(a*((d*x)+(c*y)))) = ((((a*d)+(b*c))*x)+(((a*c)+(b*d))*y)) :=
  polyCheck_sound (ρ := lookup [a,b,c,d,x,y]) r237_cert_boost_comp_y

private theorem r237_cert_boost_reverse_x : polyCheck (((PE.var TreeN.zero)*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((-(PE.var (TreeN.succ TreeN.zero)))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) ((((PE.var TreeN.zero)*(PE.var TreeN.zero))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r237_alg_boost_reverse_x (a b x y : TreeR QStar) : ((a*((a*x)+(b*y)))+((-b)*((b*x)+(a*y)))) = (((a*a)+(-(b*b)))*x) :=
  polyCheck_sound (ρ := lookup [a,b,x,y]) r237_cert_boost_reverse_x

private theorem r237_cert_boost_reverse_y : polyCheck (((-(PE.var (TreeN.succ TreeN.zero)))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((PE.var TreeN.zero)*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) ((((PE.var TreeN.zero)*(PE.var TreeN.zero))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r237_alg_boost_reverse_y (a b x y : TreeR QStar) : (((-b)*((a*x)+(b*y)))+(a*((b*x)+(a*y)))) = (((a*a)+(-(b*b)))*y) :=
  polyCheck_sound (ρ := lookup [a,b,x,y]) r237_cert_boost_reverse_y

abbrev r237L (o : OmegaNode TreeN.zero) := omegaHaarCompletion_reflection o (omegaHaarWitnessBinaryIndex o)
abbrev r237K (o : OmegaNode TreeN.zero) := omegaHaarSpectralSecondReflection o (omegaHaarWitnessBinaryIndex o)
  (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
abbrev r237g (o : OmegaNode TreeN.zero) := r161TwistedPair o (omegaHaarWitnessBinaryIndex o)

theorem r237_L_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r237L o (r230Plane o x y) = r230Plane o x (-y) :=
  omegaHaarSpectralPlane_reflection o _ _ _ _ _ (r96E_P55 o).1 x y

theorem r237_K_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r237K o (r230Plane o x y) = r230Plane o y x :=
  omegaHaarSpectralPlane_second o _ _ _ _ _ (r96E_P55 o).1 r163BinaryNormalizer_normalizes x y

theorem r237_K_square_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r237K o (r237K o (r230Plane o x y)) = r230Plane o x y := by
  rw [r237_K_plane,r237_K_plane]

theorem r237_KJ_plane (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    r237K o (r230J o (r230Plane o x y)) = omegaHaarCompletion_neg o (r230J o (r237K o (r230Plane o x y))) := by
  rw [r230_J_plane,r237_K_plane,r237_K_plane,r230_J_plane]
  refine (congrArg (fun z => r230Plane o z (-y)) (neg_neg x).symm).trans ?_
  exact (omegaHaarSpectralPlane_neg o _ _ _ _ (-x) y).symm

theorem r237_plane_pair (o : OmegaNode TreeN.zero) (x y u v : TreeR QStar) :
    omegaHaarCompletion_pair o (r230Plane o x y) (r230Plane o u v) = x*u+y*v := by
  have h1 := omegaHaarSpectralPlane_pair_left o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
    r162SevenNormalizer (r229Witness o) u v
  have h2 := omegaHaarSpectralPlane_pair_right o _ _ _ _ _ (r96E_P55 o).1 r163BinaryNormalizer_normalizes u v
  change omegaHaarCompletion_pair o (r229Witness o) (r230Plane o u v) = _ at h1
  change omegaHaarCompletion_pair o (r230V o) (r230Plane o u v) = _ at h2
  rw [r230_W_pair_one o,mul_one] at h1 h2
  change omegaHaarCompletion_pair o (omegaHaarCompletion_add o (omegaHaarCompletion_scale o x (r229Witness o))
    (omegaHaarCompletion_scale o y (r230V o))) (r230Plane o u v) = _
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,h1,h2]

theorem r237_twisted_plane (o : OmegaNode TreeN.zero) (x y u v : TreeR QStar) :
    r237g o (r230Plane o x y) (r230Plane o u v) = x*u+ -(y*v) := by
  change omegaHaarCompletion_pair o (r230Plane o x y) (r237L o (r230Plane o u v)) = _
  rw [r237_L_plane,r237_plane_pair,mul_neg]

def r237Boost (o : OmegaNode TreeN.zero) (a b : TreeR QStar) (X : R174Vector o) : R174Vector o :=
  omegaHaarCompletion_add o (omegaHaarCompletion_scale o a X) (omegaHaarCompletion_scale o b (r237K o X))

theorem r237_boost_plane (o : OmegaNode TreeN.zero) (a b x y : TreeR QStar) :
    r237Boost o a b (r230Plane o x y) = r230Plane o (a*x+b*y) (b*x+a*y) := by
  unfold r237Boost
  rw [r237_K_plane,r237_plane_scale,r237_plane_scale,r237_plane_add,add_comm (a*y) (b*x)]

theorem r237_boost_preserves_twisted (o : OmegaNode TreeN.zero) (a b x y u v : TreeR QStar)
    (h : a*a+ -(b*b) = 𝟙) :
    r237g o (r237Boost o a b (r230Plane o x y)) (r237Boost o a b (r230Plane o u v)) =
      r237g o (r230Plane o x y) (r230Plane o u v) := by
  rw [r237_boost_plane,r237_boost_plane,r237_twisted_plane,r237_twisted_plane]
  exact (r237_alg_boost_pair a b x y u v).trans (by rw [h,one_mul])

theorem r237_boost_comp (o : OmegaNode TreeN.zero) (a b c d x y : TreeR QStar) :
    r237Boost o a b (r237Boost o c d (r230Plane o x y)) =
      r237Boost o (a*c+b*d) (a*d+b*c) (r230Plane o x y) := by
  rw [r237_boost_plane,r237_boost_plane,r237_boost_plane,r237_alg_boost_comp_x,r237_alg_boost_comp_y]

theorem r237_boost_inverse (o : OmegaNode TreeN.zero) (a b x y : TreeR QStar)
    (h : a*a+ -(b*b) = 𝟙) :
    r237Boost o a (-b) (r237Boost o a b (r230Plane o x y)) = r230Plane o x y := by
  rw [r237_boost_plane,r237_boost_plane,r237_alg_boost_reverse_x,r237_alg_boost_reverse_y,h]
  simp only [one_mul]

end LocalStar.Rootless
