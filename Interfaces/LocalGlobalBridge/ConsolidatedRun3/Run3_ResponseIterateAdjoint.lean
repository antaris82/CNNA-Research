import Rootless_Global.G565HaarResponseIteration

namespace LocalStar.Rootless

theorem run3ResponseIterateAdjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_responseIterate p a d n U) V =
      omegaHaarCompletion_pair p U (omegaHaarCompletion_responseIterate p d a n V) := by
  have hp := omegaHaarCompletion_responseIterate_pair p a d n U
    (omegaHaarCompletion_responseIterate p d a n V)
  rw [omegaHaarCompletion_responseIterate_inverse p d a n V] at hp
  exact hp

end LocalStar.Rootless

#check @LocalStar.Rootless.run3ResponseIterateAdjoint
#print axioms LocalStar.Rootless.run3ResponseIterateAdjoint
