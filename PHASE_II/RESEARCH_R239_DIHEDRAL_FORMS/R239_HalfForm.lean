import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore
import RESEARCH_R237_GENESIS_DYNAMICS.R237_SplitMotion
import RESEARCH_R237_GENESIS_DYNAMICS.R237_HalfStep
import RESEARCH_R238_FORM_ORBIT.R238C_TernaryForm

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r239_cert_half_form : polyCheck (((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+(-((((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))) (((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((((PE.var TreeN.zero)*(PE.var TreeN.zero))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))+((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(((((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))+((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((((PE.var TreeN.zero)*(PE.var TreeN.zero))+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))) = true := by decide +kernel
private theorem r239_alg_half_form (a b x y u v : TreeR QStar) : ((((a*x)+(-(b*y)))*((a*u)+(-(b*v))))+(-(((b*x)+(a*y))*((b*u)+(a*v))))) = ((x*((((a*a)+(-(b*b)))*u)+(-(((b*a)+(a*b))*v))))+(-(y*((((b*a)+(a*b))*u)+(((a*a)+(-(b*b)))*v))))) :=
  polyCheck_sound (ρ := lookup [a,b,x,y,u,v]) r239_cert_half_form

theorem r239_half_pullback (o : OmegaNode TreeN.zero) (x y u v : TreeR QStar) :
    r237g o (r237HalfAction o x y) (r237HalfAction o u v) =
      r161TwistedPair o (omegaHaarWitnessTernaryIndex o) (r230Plane o x y) (r230Plane o u v) := by
  unfold r237HalfAction
  rw [r237_twisted_plane,r238C_ternary_form,r234_T_plane,r237_twisted_plane]
  have h1 := congrArg Prod.fst r237_half_coord_square
  have h2 := congrArg Prod.snd r237_half_coord_square
  change r237HalfCoord.1*r237HalfCoord.1 + -(r237HalfCoord.2*r237HalfCoord.2) = r234Cos at h1
  change r237HalfCoord.2*r237HalfCoord.1+r237HalfCoord.1*r237HalfCoord.2 = r234Sin at h2
  refine (r239_alg_half_form r237HalfCoord.1 r237HalfCoord.2 x y u v).trans ?_
  rw [h1,h2]

end LocalStar.Rootless
