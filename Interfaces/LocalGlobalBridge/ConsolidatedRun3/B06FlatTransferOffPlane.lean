import Rootless_Global.G621HaarFlatFrameConnection

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy

theorem run3FlatTransferKillsThirdEdge (p : OmegaNode TreeN.zero)
    (e f g : OmegaOrientedEdge TreeN.zero) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (C D : OmegaHaarNamedEnergyCompletion p) :
    r170OrthonormalFrame p (r163EdgeUnit p e) (r163EdgeUnit p f) ∧
    r170FlatTransfer p (r163EdgeUnit p e) (r163EdgeUnit p f) C D (r163EdgeUnit p g) =
      omegaHaarCompletion_zero p ∧
    omegaHaarCompletion_pair p (r163EdgeUnit p g) (r163EdgeUnit p g) = 𝟙 := by
  refine ⟨⟨r163EdgeUnit_pair_self p e, r163EdgeUnit_pair_self p f,
    r163EdgeUnit_pair_distinct p f e hef⟩, ?_, r163EdgeUnit_pair_self p g⟩
  unfold r170FlatTransfer r169FrameTransport r169Frame
  rw [r163EdgeUnit_pair_distinct p g e heg, r163EdgeUnit_pair_distinct p g f hfg]
  simp only [mul_zero, omegaHaarCompletion_scale_zero, omegaHaarCompletion_zero_add]

end LocalStar.Rootless

#check @LocalStar.Rootless.run3FlatTransferKillsThirdEdge
#print axioms LocalStar.Rootless.run3FlatTransferKillsThirdEdge
