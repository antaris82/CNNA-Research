import Rootless_Global.G741LabelledDtNReconstruction

open CSR CRing TField TOField ListOps

namespace LocalStar.ArithBoundary

/-- A direct, type-preserving bridge from *primitive Ω-distances* to effective
labelled DtN data. It is deliberately not an identity of geometries. -/
theorem distance_equivariance_implies_effective_DtN
    {ι : Type} [DecidableEq ι] (a : ι) (L : List ι)
    (ha : InL a L) (hn : NodupL L)
    (f : ι → LocalStar.Rootless.OmegaNode TreeN.zero)
    (hf : Function.Injective f) (σ : ι → ι)
    (hσ : Function.Injective σ)
    (hd : ∀ s t, InL s L → InL t L →
      LocalStar.Rootless.omegaComputedDistance (f s) (f t) =
      LocalStar.Rootless.omegaComputedDistance (f (σ s)) (f (σ t))) :
    ∀ s t, InL s L → InL t L →
      LocalStar.Rootless.r197LabelDtN a L ha f s t =
      LocalStar.Rootless.r197LabelDtN a L ha (fun i => f (σ i)) s t := by
  have hfg : Function.Injective (fun i => f (σ i)) := by
    intro x y hxy
    exact hσ (hf hxy)
  exact (LocalStar.Rootless.r197DtN_agreement_iff_terminal_distances
    a L ha hn f (fun i => f (σ i)) hf hfg).mpr hd

end LocalStar.ArithBoundary

#print axioms LocalStar.ArithBoundary.distance_equivariance_implies_effective_DtN
