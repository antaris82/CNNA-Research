-- R62: Direct cross-energy on potentials WITH explicitly supplied real energy limits.
-- Candidate only: not compiled; no new completeness, choice, or LUB is assumed.
import ConsolidatedR61.HaarCauchySchwarz

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy

/-- A real energy value is explicitly presented with its convergence certificate. -/
def r62EnergyConverges (U : OmegaNode TreeN.zero → TreeR QStar)
    (E : TreeR QStar) : Prop :=
  TreeR.ConvergesTo
    (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n)) E

/-- Polarized value depends on three PROVIDED energy limits, not on an unproved
    global Cauchy-to-limit principle. -/
def r62EnergyCrossValue (EU EV EUV : TreeR QStar) : TreeR QStar :=
  TreeR.ofQ omegaHalfQ * ((EUV + -EU) + -EV)

/-- Direct convergence of mixed primitive energy on arbitrary potential functions.
    No representative of a named Haar class is used. -/
theorem r62_mixedCross_converges_of_three_energy_limits
    (U V : OmegaNode TreeN.zero → TreeR QStar)
    (EU EV EUV : TreeR QStar)
    (hU : r62EnergyConverges U EU)
    (hV : r62EnergyConverges V EV)
    (hUV : r62EnergyConverges (fun x => U x + V x) EUV) :
    TreeR.ConvergesTo
      (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V)
      (r62EnergyCrossValue EU EV EUV) := by
  have h := TreeR.converges_mul
    (omegaRealConverges_constant (TreeR.ofQ omegaHalfQ))
    (TreeR.converges_add
      (TreeR.converges_add hUV (TreeR.converges_neg hU))
      (TreeR.converges_neg hV))
  have he :
      (fun n => TreeR.ofQ omegaHalfQ *
        ((omegaRealEnergyOn (fun x => U x + V x) (omegaEdgeExhaustion n) +
            -omegaRealEnergyOn U (omegaEdgeExhaustion n)) +
            -omegaRealEnergyOn V (omegaEdgeExhaustion n))) =
      (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V) :=
    funext (fun n => omegaRealPrimitiveCross_polarize (omegaEdgeExhaustion n) U V)
  change TreeR.ConvergesTo
    (fun n => TreeR.ofQ omegaHalfQ *
      ((omegaRealEnergyOn (fun x => U x + V x) (omegaEdgeExhaustion n) +
          -omegaRealEnergyOn U (omegaEdgeExhaustion n)) +
          -omegaRealEnergyOn V (omegaEdgeExhaustion n)))
    (r62EnergyCrossValue EU EV EUV) at h
  rw [he] at h
  exact h

/-- Quantitative Cauchy–Schwarz for this direct energy value.  All three
    convergence assumptions are visible in the signature. -/
theorem r62_directEnergy_cauchySchwarz
    (U V : OmegaNode TreeN.zero → TreeR QStar)
    (EU EV EUV : TreeR QStar)
    (hU : r62EnergyConverges U EU)
    (hV : r62EnergyConverges V EV)
    (hUV : r62EnergyConverges (fun x => U x + V x) EUV) :
    r62EnergyCrossValue EU EV EUV * r62EnergyCrossValue EU EV EUV ≤ EU * EV := by
  apply omegaConverges_le_of_pointwise
    (fun n =>
      omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V *
      omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V)
    (fun n =>
      omegaRealEnergyOn U (omegaEdgeExhaustion n) *
      omegaRealEnergyOn V (omegaEdgeExhaustion n))
  · exact TreeR.converges_mul
      (r62_mixedCross_converges_of_three_energy_limits U V EU EV EUV hU hV hUV)
      (r62_mixedCross_converges_of_three_energy_limits U V EU EV EUV hU hV hUV)
  · exact TreeR.converges_mul hU hV
  · intro n
    exact r61C_primitiveCross_cauchySchwarz (omegaEdgeExhaustion n) U V

/-- Independence of separately provided mixed-energy limits. -/
theorem r62_mixedCross_limit_unique
    (U V : OmegaNode TreeN.zero → TreeR QStar)
    (EU EV EUV L : TreeR QStar)
    (hU : r62EnergyConverges U EU)
    (hV : r62EnergyConverges V EV)
    (hUV : r62EnergyConverges (fun x => U x + V x) EUV)
    (hL : TreeR.ConvergesTo
      (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V) L) :
    L = r62EnergyCrossValue EU EV EUV :=
  TreeR.limit_unique hL
    (r62_mixedCross_converges_of_three_energy_limits U V EU EV EUV hU hV hUV)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r62_mixedCross_converges_of_three_energy_limits
#print axioms LocalStar.Rootless.r62_directEnergy_cauchySchwarz
#print axioms LocalStar.Rootless.r62_mixedCross_limit_unique
