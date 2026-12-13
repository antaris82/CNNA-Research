import Rootless_Global.G761SigmaOneArithHierarchy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless




theorem r35NamedPositiveTrace_of_sigmaOne {K : Type} [TOField K]
    (hs : r35SigmaOneComprehension) (g : TreeN → CSeq K) :
    ∃ b : TreeN → Bool, ∀ n,
      b n = true ↔ (𝟘 : TreeR K) < TreeR.mkR (g n) := by
  have hl : TreeR.LPO := r35LPO_of_sigmaOneComprehension hs
  obtain ⟨b, hb⟩ := hs (fun n k => r35posGap (reg (g n)) k)
  refine ⟨b, fun n => ?_⟩
  have hx : TreeR.mkR (CSeq.ofRegular (reg (g n)) (isRegular_reg (g n))) =
      TreeR.mkR (g n) := mkR_reg (g n)
  rw [hb n, ← hx]
  exact (r35pos_iff_posGap hl (isRegular_reg (g n))).symm


theorem r35NamedComparisonTrace_of_sigmaOne {K : Type} [TOField K]
    (hs : r35SigmaOneComprehension)
    (x : TreeN → TreeR K) (p : TreeN → K) (g : TreeN → CSeq K)
    (hg : ∀ n, TreeR.mkR (g n) = x n + -TreeR.ofQ (p n)) :
    ∃ b : TreeN → Bool, ∀ n,
      b n = true ↔ TreeR.ofQ (p n) < x n := by
  obtain ⟨b, hb⟩ := r35NamedPositiveTrace_of_sigmaOne hs g
  refine ⟨b, fun n => ?_⟩
  constructor
  · intro hbit
    have hp : (𝟘 : TreeR K) < TreeR.mkR (g n) := (hb n).mp hbit
    have hpos : RPos (TreeR.mkR (g n)) := (TreeR.pos_iff _).1 hp
    rw [hg n] at hpos
    exact hpos
  · intro hlt
    apply (hb n).mpr
    apply (TreeR.pos_iff _).2
    rw [hg n]
    exact hlt


theorem r35TailTight_of_namedEnergies_sigmaOne
    (hs : r35SigmaOneComprehension)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U)
    (names : TreeN → CSeq QStar)
    (hn : ∀ n, TreeR.mkR (names n) =
      omegaRealEnergyOn U (omegaEdgeExhaustion n)) :
    OmegaRealTailTight U := by
  obtain ⟨M, hM⟩ := id hU
  apply (r27TailTight_iff_exhaustion_near U).mpr
  intro k
  exact r27NamedRealNear_of_lpo (r35LPO_of_sigmaOneComprehension hs)
    (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n))
    names hn M (fun n => hM _ (omegaEdgeExhaustion_nodup n)) k


theorem r35TailTight_of_perPrecision_sigmaOne
    (hs : r35SigmaOneComprehension)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U)
    (hp : r29PerPrecisionApprox
      (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n))) :
    OmegaRealTailTight U :=
  r29TailTight_of_lpo_energyProfile
    (r35LPO_of_sigmaOneComprehension hs) U hU hp


theorem r35TailTight_of_edgeNames_sigmaOne
    (hs : r35SigmaOneComprehension)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U)
    (hn : r26EdgeNaming (omegaRealEdgeDrop U)) :
    OmegaRealTailTight U :=
  r27TailTight_of_lpo_names (r35LPO_of_sigmaOneComprehension hs) U hU hn

end Rootless
end LocalStar
