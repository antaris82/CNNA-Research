import RESEARCH_R237_GENESIS_DYNAMICS.R237_SplitMotion
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_PathSupport

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex}

theorem r252_plane_gram (D : R252RankData o a d) (x y s t : TreeR QStar) :
    omegaHaarCompletion_pair o (r252Plane D x y) (r252Plane D s t) =
      omegaHaarCompletion_pair o D.U D.U*(x*s) + omegaHaarCompletion_pair o D.U D.U*(y*t) :=
  r169Frame_pair o D.U (r252V D) _ _ rfl
    (omegaHaarSpectralComplex_pair_isometry o a d D.r D.U D.U
      (omegaHaarSpectralComplex_square o a d D.r D.l D.U D.mode D.norm))
    (omegaHaarSpectralComplex_diagonal_zero o a d D.r D.U) x y s t

theorem r252_twisted_plane (D : R252RankData o a d) (x y s t : TreeR QStar) :
    r161TwistedPair o a (r252Plane D x y) (r252Plane D s t) =
      omegaHaarCompletion_pair o D.U D.U*(x*s + -(y*t)) := by
  change omegaHaarCompletion_pair o (r252Plane D x y) (omegaHaarCompletion_reflection o a (r252Plane D s t)) = _
  rw [r252_split_plane,r252_plane_gram,left_distrib] <;> simp only [mul_neg]

theorem r252_split_square (D : R252RankData o a d) (x y : TreeR QStar) :
    omegaHaarSpectralSecondReflection o a d D.r (omegaHaarSpectralSecondReflection o a d D.r (r252Plane D x y)) = r252Plane D x y :=
  omegaHaarSpectralPlane_second_involution o a d D.r D.l D.U D.mode D.norm x y

theorem r252_boost_pair (D : R252RankData o a d) (c s x y u v : TreeR QStar)
    (h : c*c + -(s*s) = 𝟙) :
    r161TwistedPair o a (r252Plane D (c*x+s*y) (s*x+c*y)) (r252Plane D (c*u+s*v) (s*u+c*v)) =
      r161TwistedPair o a (r252Plane D x y) (r252Plane D u v) := by
  rw [r252_twisted_plane,r252_twisted_plane]
  apply congrArg (fun z : TreeR QStar => omegaHaarCompletion_pair o D.U D.U*z)
  exact (r237_alg_boost_pair c s x y u v).trans (by rw [h,one_mul])

end
end LocalStar.Rootless
