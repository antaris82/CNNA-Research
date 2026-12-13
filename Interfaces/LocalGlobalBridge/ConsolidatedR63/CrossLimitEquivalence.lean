-- R63 research candidate: no new completeness axiom; converses are conditional.
import ConsolidatedR62.EnergyLimitCross

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

/-- If two energy series and the mixed cross series have limits, the energy
    of their sum has a limit, with the explicit polarization value. -/
theorem r63_sumEnergy_converges_of_crossLimit
    (U V : OmegaNode TreeN.zero → TreeR QStar)
    (EU EV B : TreeR QStar)
    (hU : r62EnergyConverges U EU)
    (hV : r62EnergyConverges V EV)
    (hB : TreeR.ConvergesTo
      (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V) B) :
    r62EnergyConverges (fun x => U x + V x) (EU + EV + omegaRealTwo * B) := by
  have h := TreeR.converges_add (TreeR.converges_add hU hV)
    (TreeR.converges_mul (omegaRealConverges_constant omegaRealTwo) hB)
  have he :
      (fun n => omegaRealEnergyOn (fun x => U x + V x) (omegaEdgeExhaustion n)) =
      (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n) +
        omegaRealEnergyOn V (omegaEdgeExhaustion n) +
        omegaRealTwo * omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V) :=
    funext (fun n => omegaRealEnergyOn_polarize (omegaEdgeExhaustion n) U V)
  unfold r62EnergyConverges
  rw [he]
  exact h

/-- Exact *existence* equivalence, conditional on both individual energy
    limits. This does not manufacture a mixed limit from two limits alone. -/
theorem r63_sumEnergyLimit_exists_iff_crossLimit_exists
    (U V : OmegaNode TreeN.zero → TreeR QStar)
    (EU EV : TreeR QStar)
    (hU : r62EnergyConverges U EU)
    (hV : r62EnergyConverges V EV) :
    (∃ EUV : TreeR QStar,
      r62EnergyConverges (fun x => U x + V x) EUV) ↔
    (∃ B : TreeR QStar,
      TreeR.ConvergesTo
        (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V) B) := by
  constructor
  · rintro ⟨EUV, hUV⟩
    exact ⟨r62EnergyCrossValue EU EV EUV,
      r62_mixedCross_converges_of_three_energy_limits U V EU EV EUV hU hV hUV⟩
  · rintro ⟨B, hB⟩
    exact ⟨EU + EV + omegaRealTwo * B,
      r63_sumEnergy_converges_of_crossLimit U V EU EV B hU hV hB⟩

#print axioms LocalStar.Rootless.r63_sumEnergy_converges_of_crossLimit
#print axioms LocalStar.Rootless.r63_sumEnergyLimit_exists_iff_crossLimit_exists
