import Rootless_Global.G17SiblingFreeResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- Although Omega has infinitely many primitive child labels, the optimal
-- potential for finitely many sibling terminals has finite outgoing current.

theorem omegaSiblingMeanPotential_flux_in (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (g : OmegaNode TreeN.zero → QStar)
    (c : TreeN) (hc : InL c cs) :
    omegaOutFlux TreeN.zero v (omegaSiblingMeanPotential v cs g) c =
      omegaSiblingMean v cs g + -g (omegaStep TreeN.zero v c) := by
  have h := omegaSiblingFinitePotential_drop v cs hcs
    (fun d => g (omegaStep TreeN.zero v d))
    (omegaSiblingMean v cs g) c hc
  change omegaOutFlux TreeN.zero v (omegaSiblingMeanPotential v cs g) c =
    -(g (omegaStep TreeN.zero v c) + -omegaSiblingMean v cs g) at h
  exact h.trans (CRing.neg_sub'
    (omegaSiblingMean v cs g) (g (omegaStep TreeN.zero v c)))

theorem omegaSiblingMeanPotential_flux_out (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (g : OmegaNode TreeN.zero → QStar)
    (c : TreeN) (hc : ¬ InL c cs) :
    omegaOutFlux TreeN.zero v (omegaSiblingMeanPotential v cs g) c = 𝟘 := by
  have he : ¬ InL (v, c) (omegaSiblingEdges v cs) := by
    intro hx
    obtain ⟨d, hd, heq⟩ := inL_mapL_inv hx
    have hcd : c = d := congrArg Prod.snd heq
    exact hc (by rw [hcd]; exact hd)
  change omegaEdgeDrop TreeN.zero (omegaSiblingMeanPotential v cs g) (v, c) = 𝟘
  exact omegaSiblingFinitePotential_noExterior v cs
    (fun d => g (omegaStep TreeN.zero v d))
    (omegaSiblingMean v cs g) (v, c) he

theorem omegaSiblingMeanPotential_finiteFlux (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (g : OmegaNode TreeN.zero → QStar) :
    omegaFiniteOutFlux TreeN.zero v (omegaSiblingMeanPotential v cs g) := by
  refine ⟨cs, ?_⟩
  intro c hc
  exact omegaSiblingMeanPotential_flux_out v cs g c hc

theorem omegaSiblingMeanPotential_Kirchhoff (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) :
    sumL cs (fun c => omegaOutFlux TreeN.zero v
      (omegaSiblingMeanPotential v cs g) c) = 𝟘 := by
  have hh : sumL cs (fun c => omegaOutFlux TreeN.zero v
      (omegaSiblingMeanPotential v cs g) c) =
      sumL cs (fun c => omegaSiblingMean v cs g +
        -g (omegaStep TreeN.zero v c)) := by
    apply sumL_congr
    intro c hc
    exact omegaSiblingMeanPotential_flux_in v cs hcs g c hc
  rw [hh]
  exact omegaFiniteMean_balance cs hne
    (fun c => g (omegaStep TreeN.zero v c))

theorem omegaSiblingMeanPotential_Kirchhoff_on_extension
    (v : OmegaNode TreeN.zero)
    (cs F : List TreeN) (hcs : NodupL cs)
    (hF : NodupL F) (hne : ∃ c, InL c cs)
    (hsub : ∀ c, InL c cs → InL c F)
    (g : OmegaNode TreeN.zero → QStar) :
    sumL F (fun c => omegaOutFlux TreeN.zero v
      (omegaSiblingMeanPotential v cs g) c) = 𝟘 := by
  have ht := sumL_sub_carrier hcs hF hsub
    (f := fun c => omegaOutFlux TreeN.zero v
      (omegaSiblingMeanPotential v cs g) c)
    (fun c _ hc => omegaSiblingMeanPotential_flux_out v cs g c hc)
  calc
    sumL F (fun c => omegaOutFlux TreeN.zero v
        (omegaSiblingMeanPotential v cs g) c) =
      sumL cs (fun c => omegaOutFlux TreeN.zero v
        (omegaSiblingMeanPotential v cs g) c) := ht.symm
    _ = 𝟘 := omegaSiblingMeanPotential_Kirchhoff v cs hcs hne g

end Rootless
end LocalStar
