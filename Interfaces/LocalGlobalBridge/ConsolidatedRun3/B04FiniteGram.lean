import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.Run3B04

theorem finiteEdgeGram (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (a b : OmegaOrientedEdge TreeN.zero → TreeR QStar) :
    omegaHaarCompletion_pair p (r164EdgeSum p F a) (r164EdgeSum p F b) =
      SComplex.sumRL F (fun e => a e * b e) := by
  rw [r164EdgeSum_pair_right]
  apply SComplex.sumRL_congr
  intro e he
  rw [r164EdgeSum_coord_in p F hF a e he, mul_comm (b e) (a e)]

end LocalStar.Rootless.Run3B04

#check @LocalStar.Rootless.Run3B04.finiteEdgeGram
#print axioms LocalStar.Rootless.Run3B04.finiteEdgeGram
