import Rootless_Global.G606HaarShellCrossCoordinates

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r167MarkedShell_transfer (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (U : OmegaHaarNamedEnergyCompletion p) :
    r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r164MarkedShellProjector p v cs U) =
      omegaHaarCompletion_scale p (r164EdgeCoord p (r164MarkedShellProjector p v cs U) (v,c))
        (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) :=
  r164ShellProjection_transfer p _ _ (r164MarkedShell_nodup v cs hc)
    (r164MarkedShell_nodup (omegaStep TreeN.zero v c) ds hd) _ _ _ _ (v,c)
    (fun f hf hg => r164MarkedShell_adjacent_overlap v c cs ds f hf hg) U

theorem r167ThreeShell_transfer (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hm : InL d ds) (U : OmegaHaarNamedEnergyCompletion p) :
    let w := omegaStep TreeN.zero v c
    let x := omegaStep TreeN.zero w d
    r164MarkedShellProjector p x es (r164MarkedShellProjector p w ds (r164MarkedShellProjector p v cs U)) =
      omegaHaarCompletion_scale p (r164EdgeCoord p (r164MarkedShellProjector p v cs U) (v,c) * r164MarkedShellReciprocal ds)
        (r164MarkedShellProjector p x es (r163EdgeUnit p (w,d))) := by
  dsimp only
  rw [r167MarkedShell_transfer p v c cs ds hc hd,
    r165SelfAdjoint_scale p _ (r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es)]
  have h := r167MarkedShell_transfer p (omegaStep TreeN.zero v c) d ds es hd he (r163EdgeUnit p (v,c))
  rw [r167MiddleShell_cross_coord p v c d ds hd hm] at h
  rw [h,omegaHaarCompletion_scale_mul]

theorem r167ThreeShell_mode_transfer (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hm : InL d ds) (hv : InL c cs) :
    let w := omegaStep TreeN.zero v c
    let x := omegaStep TreeN.zero w d
    r164MarkedShellProjector p x es (r164MarkedShellProjector p w ds (r165ShellMode p v c cs)) =
      omegaHaarCompletion_scale p ((𝟙 + -r164MarkedShellReciprocal cs) * r164MarkedShellReciprocal ds)
        (r164MarkedShellProjector p x es (r163EdgeUnit p (w,d))) := by
  have h := r167ThreeShell_transfer p v c d cs ds es hc hd he hm (r163EdgeUnit p (v,c))
  dsimp only at h ⊢
  rw [r167MarkedShell_mode_coord_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv)] at h
  exact h

end Rootless
end LocalStar
