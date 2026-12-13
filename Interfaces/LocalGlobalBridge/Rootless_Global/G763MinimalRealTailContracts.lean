import Rootless_Global.G762NamedLocalEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem r36TailTight_of_namedEnergies_lpo
    (hl : TreeR.LPO)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U)
    (names : TreeN → CSeq QStar)
    (hn : ∀ n, TreeR.mkR (names n) =
      omegaRealEnergyOn U (omegaEdgeExhaustion n)) :
    OmegaRealTailTight U := by
  obtain ⟨M, hM⟩ := id hU
  apply (r27TailTight_iff_exhaustion_near U).mpr
  intro k
  exact r27NamedRealNear_of_lpo hl
    (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n))
    names hn M (fun n => hM _ (omegaEdgeExhaustion_nodup n)) k

theorem r36TailTight_of_perPrecision_lpo
    (hl : TreeR.LPO)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U)
    (hp : r29PerPrecisionApprox
      (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n))) :
    OmegaRealTailTight U :=
  r29TailTight_of_lpo_energyProfile hl U hU hp

theorem r36TailTight_of_edgeNames_lpo
    (hl : TreeR.LPO)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U)
    (hn : r26EdgeNaming (omegaRealEdgeDrop U)) :
    OmegaRealTailTight U :=
  r27TailTight_of_lpo_names hl U hU hn

theorem r36ComparisonChoice_iff_lifting_of_sigmaOne {K : Type} [TOField K]
    (hs : r35SigmaOneComprehension) :
    r31ComparisonChoice K ↔ TreeR.SequenceLifting K := by
  constructor
  · exact r31SequenceLifting_of_comparisonChoice
  · intro hlift
    exact (r35ComparisonChoice_iff_sigmaOne_lifting).mpr ⟨hs, hlift⟩

theorem r36PositiveTrace_iff_lifting_of_sigmaOne {K : Type} [TOField K]
    (hs : r35SigmaOneComprehension) :
    r34PositiveTraceChoice K ↔ TreeR.SequenceLifting K := by
  constructor
  · intro hc
    exact ((r35PositiveTrace_iff_sigmaOne_lifting).mp hc).2
  · intro hlift
    exact (r35PositiveTrace_iff_sigmaOne_lifting).mpr ⟨hs, hlift⟩

end Rootless
end LocalStar
