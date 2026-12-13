import Rootless_Global.G189FiniteHaarDualRefinement

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSiblingCurrentSource (j : TreeN → QStar) : OmegaNode TreeN.zero → QStar :=
  fun x => -j (omegaIncoming TreeN.zero x)

theorem omegaSiblingCurrentSource_step (v : OmegaNode TreeN.zero)
    (j : TreeN → QStar) (c : TreeN) :
    omegaSiblingCurrentSource j (omegaStep TreeN.zero v c) = -j c := by
  unfold omegaSiblingCurrentSource
  rw [omegaIncoming_step]

theorem omegaSiblingCurrentSource_mean_zero
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (j : TreeN → QStar)
    (hj : sumL cs j = 𝟘) :
    omegaSiblingMean v cs (omegaSiblingCurrentSource j) = 𝟘 := by
  unfold omegaSiblingMean omegaFiniteMean
  have hf : (fun c => omegaSiblingCurrentSource j (omegaStep TreeN.zero v c)) =
      (fun c => -j c) := by
    funext c
    exact omegaSiblingCurrentSource_step v j c
  rw [hf, sumL_neg, hj, neg_zero, mul_zero]

theorem omegaSiblingCurrentSource_flux
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (j : TreeN → QStar) (hj : sumL cs j = 𝟘)
    (c : TreeN) (hc : InL c cs) :
    omegaOutFlux TreeN.zero v
      (omegaSiblingMeanPotential v cs (omegaSiblingCurrentSource j)) c = j c := by
  rw [omegaSiblingMeanPotential_flux_in v cs hcs, omegaSiblingCurrentSource_mean_zero v cs j hj,
    omegaSiblingCurrentSource_step v j c, neg_neg, zero_add]
  exact hc

theorem omegaSiblingCurrentSource_energy
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (j : TreeN → QStar)
    (hj : sumL cs j = 𝟘) :
    omegaSiblingMeanEnergy v cs (omegaSiblingCurrentSource j) =
      sumL cs (fun c => j c * j c) := by
  unfold omegaSiblingMeanEnergy
  rw [omegaSiblingCurrentSource_mean_zero v cs j hj]
  apply sumL_congr
  intro c _
  rw [omegaSiblingCurrentSource_step v j c, neg_neg, zero_add]

theorem omegaSiblingBalancedCurrent_global_response
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (j : TreeN → QStar) (hj : sumL cs j = 𝟘) :
    ∃ U E, OmegaFiniteFreeResponse (omegaSiblingTerminals v cs)
        (omegaSiblingCurrentSource j) U E ∧
      (∀ c, InL c cs → omegaOutFlux TreeN.zero v U c = j c) ∧
      (∀ c, ¬ InL c cs → omegaOutFlux TreeN.zero v U c = 𝟘) ∧
      E = sumL cs (fun c => j c * j c) := by
  refine ⟨omegaSiblingMeanPotential v cs (omegaSiblingCurrentSource j),
    omegaSiblingMeanEnergy v cs (omegaSiblingCurrentSource j),
    omegaFiniteFreeResponse_finiteSiblings v cs hcs hne (omegaSiblingCurrentSource j), ?_, ?_, ?_⟩
  · exact omegaSiblingCurrentSource_flux v cs hcs j hj
  · exact omegaSiblingMeanPotential_flux_out v cs (omegaSiblingCurrentSource j)
  · exact omegaSiblingCurrentSource_energy v cs j hj

theorem omegaSiblingCurrentSource_center_zero
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (j : TreeN → QStar)
    (hj : sumL cs j = 𝟘) :
    omegaSiblingMeanPotential v cs (omegaSiblingCurrentSource j) v = 𝟘 := by
  unfold omegaSiblingMeanPotential
  rw [omegaSiblingFinitePotential_parent, omegaSiblingCurrentSource_mean_zero v cs j hj]

theorem omegaSiblingCurrentSource_terminal_voltage
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (j : TreeN → QStar) (c : TreeN) (hc : InL c cs) :
    omegaSiblingMeanPotential v cs (omegaSiblingCurrentSource j)
      (omegaStep TreeN.zero v c) = -j c := by
  rw [omegaSiblingMeanPotential_terminal v cs hcs (omegaSiblingCurrentSource j)
    (omegaStep TreeN.zero v c) (inL_mapL (fun d => omegaStep TreeN.zero v d) hc),
    omegaSiblingCurrentSource_step]

theorem omegaSiblingCurrent_response_iff_balanced
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (j : TreeN → QStar) :
    (∃ U E, OmegaFiniteFreeResponse (omegaSiblingTerminals v cs)
        (omegaSiblingCurrentSource j) U E ∧
      ∀ c, InL c cs → omegaOutFlux TreeN.zero v U c = j c) ↔
    sumL cs j = 𝟘 := by
  constructor
  · intro h
    obtain ⟨U, E, hU, hflux⟩ := h
    obtain ⟨anchorChild, ha⟩ := hne
    have hAnchor : InL (omegaStep TreeN.zero v anchorChild) (omegaSiblingTerminals v cs) :=
      inL_mapL (fun d => omegaStep TreeN.zero v d) ha
    have heq := omegaFiniteFreeResponse_unique_potential_independent
      (omegaStep TreeN.zero v anchorChild) (omegaSiblingTerminals v cs) hAnchor
      (omegaSiblingCurrentSource j) U (omegaSiblingMeanPotential v cs (omegaSiblingCurrentSource j))
      E (omegaSiblingMeanEnergy v cs (omegaSiblingCurrentSource j)) hU
      (omegaFiniteFreeResponse_finiteSiblings v cs hcs ⟨anchorChild, ha⟩ (omegaSiblingCurrentSource j))
    have hsum : sumL cs j = sumL cs (fun c => omegaOutFlux TreeN.zero v
        (omegaSiblingMeanPotential v cs (omegaSiblingCurrentSource j)) c) := by
      apply sumL_congr
      intro c hc
      rw [← heq]
      exact (hflux c hc).symm
    rw [hsum]
    exact omegaSiblingMeanPotential_Kirchhoff v cs hcs ⟨anchorChild, ha⟩ (omegaSiblingCurrentSource j)
  · intro hj
    obtain ⟨U,E,hU,hflux,_,_⟩ := omegaSiblingBalancedCurrent_global_response v cs hcs hne j hj
    exact ⟨U,E,hU,hflux⟩

end Rootless
end LocalStar
