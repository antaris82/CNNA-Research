import Rootless_Global.G758PositiveTraceChoice

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! G759. The negative energy certificate already contradicts tail-tightness
    intuitionistically; only its extraction from a negation uses LPO and
    UniqueBinaryChoice. -/

def r34EnergyCounterprecision (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∃ k : TreeN, ∀ i : TreeN, ∃ n : TreeN,
    ¬ (omegaRealEnergyOn U (omegaEdgeExhaustion n) ≤
        omegaRealEnergyOn U (omegaEdgeExhaustion i) + TreeR.ofQ (eps k))

theorem r34Counterprecision_not_tailTight
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hc : r34EnergyCounterprecision U) : ¬ OmegaRealTailTight U := by
  intro ht
  obtain ⟨k, hk⟩ := hc
  obtain ⟨i, hi⟩ := (r27TailTight_iff_exhaustion_near U).mp ht k
  obtain ⟨n, hn⟩ := hk i
  exact hn (hi n)

theorem r34Counterprecision_of_not_tailTight
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hn : ¬ OmegaRealTailTight U) : r34EnergyCounterprecision U :=
  r33NotTailTight_counterprecision hl hu U hn

theorem r34Counterprecision_iff_not_tailTight
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (U : OmegaNode TreeN.zero → TreeR QStar) :
    r34EnergyCounterprecision U ↔ ¬ OmegaRealTailTight U :=
  ⟨r34Counterprecision_not_tailTight U,
    r34Counterprecision_of_not_tailTight hl hu U⟩

theorem r34TailTight_or_counterprecision
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaRealTailTight U ∨ r34EnergyCounterprecision U := by
  cases r33TailTight_decided hl hu U with
  | inl ht => exact Or.inl ht
  | inr hn => exact Or.inr (r34Counterprecision_of_not_tailTight hl hu U hn)

theorem r34BoundedEnergy_no_counterprecision
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U) : ¬ r34EnergyCounterprecision U :=
  fun hc => (r34Counterprecision_not_tailTight U hc)
    (r29RealTailTight_of_lpo_uniqueBinary hl hu U hU)

end Rootless
end LocalStar
