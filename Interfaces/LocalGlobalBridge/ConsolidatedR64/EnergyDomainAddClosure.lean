import ConsolidatedR63.CrossLimitEquivalence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

def r64HasEnergyLimit (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∃ E : TreeR QStar, r62EnergyConverges U E

def r64EnergyLimitAddClosed : Prop :=
  ∀ U V : OmegaNode TreeN.zero → TreeR QStar,
    r64HasEnergyLimit U → r64HasEnergyLimit V →
    r64HasEnergyLimit (fun x => U x + V x)

def r64EnergyLimitCrossConvergent : Prop :=
  ∀ U V : OmegaNode TreeN.zero → TreeR QStar,
    r64HasEnergyLimit U → r64HasEnergyLimit V →
    ∃ B : TreeR QStar,
      TreeR.ConvergesTo
        (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V) B

theorem r64_energyLimit_addClosed_iff_crossConvergent :
    r64EnergyLimitAddClosed ↔ r64EnergyLimitCrossConvergent := by
  constructor
  · intro h U V hU hV
    obtain ⟨EU, heU⟩ := hU
    obtain ⟨EV, heV⟩ := hV
    exact (r63_sumEnergyLimit_exists_iff_crossLimit_exists U V EU EV heU heV).mp
      (h U V ⟨EU, heU⟩ ⟨EV, heV⟩)
  · intro h U V hU hV
    obtain ⟨EU, heU⟩ := hU
    obtain ⟨EV, heV⟩ := hV
    exact (r63_sumEnergyLimit_exists_iff_crossLimit_exists U V EU EV heU heV).mpr
      (h U V ⟨EU, heU⟩ ⟨EV, heV⟩)

#print axioms LocalStar.Rootless.r64_energyLimit_addClosed_iff_crossConvergent
