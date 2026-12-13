import Rootless_Global.G300CertifiedCutSupremum

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFiniteCutTruncation_energy_isLUB
    (a : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    TreeR.IsLUB
      (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (omegaFiniteCutTruncation a F U v)))
      (TreeR.ofQ (omegaEnergyOn TreeN.zero U F)) := by
  constructor
  · intro x hx
    obtain ⟨G, hG, rfl⟩ := hx
    rw [omegaRealEnergyOn_ofQ]
    exact TreeR.ofQ_le_ofQ (omegaFiniteCutTruncation_globalBound a F hF U G hG)
  · intro y hy
    apply hy
    refine ⟨F, hF, ?_⟩
    rw [omegaRealEnergyOn_ofQ, omegaFiniteCutTruncation_energyOn a F hF U]

theorem omegaCertifiedCut_bounded (U : OmegaNode TreeN.zero → QStar)
    (C : OmegaCertifiedCut U) : omegaBoundedEnergy TreeN.zero U := by
  refine ⟨omegaEnergyOn TreeN.zero U (C.cuts (C.modulus TreeN.zero)) +
    eps (K := QStar) TreeN.zero, ?_⟩
  intro F hF
  exact omegaEnergyOn_le_cut_add_tail U (C.cuts (C.modulus TreeN.zero)) F
    (C.nodup _) hF (eps TreeN.zero) (C.tail TreeN.zero)

theorem omegaCertifiedCutLimit_energy_isLUB
    (a : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) (C : OmegaCertifiedCut U) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaCertifiedCutLimit a U C).potential)
      (omegaCertifiedCutEnergySupData U C).sup := by
  rw [omegaCertifiedCutLimit_identified a U hU C]
  exact omegaCertifiedCutEnergy_pinned_isLUB U C a hU

theorem omegaCertifiedCutLimit_energy_isLUB_unconditional
    (a : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (C : OmegaCertifiedCut U) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaCertifiedCutLimit a U C).potential)
      (omegaCertifiedCutEnergySupData U C).sup :=
  omegaCertifiedCutLimit_energy_isLUB a U (omegaCertifiedCut_bounded U C) C

theorem omegaCertifiedCut_stage_globalEnergies_converge
    (a : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (C : OmegaCertifiedCut U) :
    (∀ k : TreeN, TreeR.IsLUB
      (OmegaRealSampleEnergySet (fun v => TreeR.ofQ
        (omegaFiniteCutTruncation a (C.cuts (C.modulus k)) U v)))
      (TreeR.ofQ (omegaEnergyOn TreeN.zero U (C.cuts (C.modulus k))))) ∧
    TreeR.ConvergesTo
      (fun k => TreeR.ofQ (omegaEnergyOn TreeN.zero U (C.cuts (C.modulus k))))
      (omegaCertifiedCutEnergySupData U C).sup := by
  constructor
  · intro k
    exact omegaFiniteCutTruncation_energy_isLUB a U _ (C.nodup _)
  · exact omegaCertifiedCutEnergy_samples_converge U C

end Rootless
end LocalStar
