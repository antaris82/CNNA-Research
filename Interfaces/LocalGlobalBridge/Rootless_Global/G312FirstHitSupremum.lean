import Rootless_Global.G311FirstHitCertificateEquivalence
import Rootless_Global.G300CertifiedCutSupremum

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFirstHit_SupData_decides
    (p : TreeN → Bool)
    (D : TreeR.SupData (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (omegaFirstHitData p v)))) :
    (∃ n, p n = true) ∨ (∀ n, p n = false) := by
  let k := TreeN.succ TreeN.zero
  obtain ⟨F, hF, hFval⟩ := D.mem (TreeN.succ (TreeN.succ k))
  cases omegaFirstHitData_energy_dichotomy p F with
  | inl h => exact Or.inl h
  | inr hz =>
      have hval : D.s (TreeN.succ (TreeN.succ k)) = 𝟘 := by
        rw [hFval, omegaRealEnergyOn_ofQ, hz, TreeR.ofQ_zero]
      have hup := D.sup_approx k
      rw [hval, zero_add] at hup
      apply Or.inr
      intro n
      apply TreeR.bool_false_of_ne_true
      intro hp
      obtain ⟨v, c, he⟩ := (omegaCofinalFirstHitEncoding (fun _ => [])).hit p n hp
      change omegaEdgeCost TreeN.zero (omegaFirstHitData p) (v, c) = 𝟙 at he
      have hlo : (𝟙 : TreeR QStar) ≤ D.sup := by
        have h := D.le_sup ⟨[(v, c)], ⟨fun h => h.elim, trivial⟩, rfl⟩
        rw [omegaRealEnergyOn_singleton, omegaRealEdgeCost_ofQ, he, TreeR.ofQ_one] at h
        exact h
      have hbad := TreeR.le_trans hlo hup
      have hlt : eps (K := QStar) k < 𝟙 := by
        change eps (K := QStar) (TreeN.succ TreeN.zero) < 𝟙
        rw [← eps_zero]
        exact eps_succ_lt TreeN.zero
      have hbadq : (𝟙 : QStar) ≤ eps k := by
        apply TreeR.le_of_ofQ_le
        rw [TreeR.ofQ_one]
        exact hbad
      exact TOField.not_lt_of_le hbadq hlt

theorem omegaFirstHit_SupData_iff_decision (p : TreeN → Bool) :
    Nonempty (TreeR.SupData (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (omegaFirstHitData p v)))) ↔
      ((∃ n, p n = true) ∨ (∀ n, p n = false)) := by
  constructor
  · intro h
    obtain ⟨D⟩ := h
    exact omegaFirstHit_SupData_decides p D
  · intro h
    obtain ⟨C⟩ := (omegaFirstHit_certificate_iff_decision p).mpr h
    exact ⟨omegaCertifiedCutEnergySupData _ C⟩

theorem omegaAllFirstHit_SupData_iff_LPO :
    (∀ p : TreeN → Bool,
      Nonempty (TreeR.SupData (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (omegaFirstHitData p v))))) ↔
      TreeR.LPO := by
  constructor
  · intro h p
    exact (omegaFirstHit_SupData_iff_decision p).mp (h p)
  · intro h p
    exact (omegaFirstHit_SupData_iff_decision p).mpr (h p)

def omegaPinnedToUnpinnedEnergySupData
    (U : OmegaNode TreeN.zero → QStar) (a : OmegaNode TreeN.zero)
    (hU : omegaBoundedEnergy TreeN.zero U)
    (D : TreeR.SupData (OmegaRealSampleEnergySet (omegaPinnedRationalPotential a U hU).potential)) :
    TreeR.SupData (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v))) where
  u := D.u
  s := D.s
  mem := by
    intro k
    obtain ⟨F, hF, he⟩ := D.mem k
    refine ⟨F, hF, ?_⟩
    change D.s k = omegaRealEnergyOn
      (fun v => TreeR.ofQ (U v) + -TreeR.ofQ (U a)) F at he
    rw [omegaRealEnergyOn_shift] at he
    exact he
  upper := by
    intro k x hx
    apply D.upper k x
    obtain ⟨F, hF, he⟩ := hx
    refine ⟨F, hF, ?_⟩
    change x = omegaRealEnergyOn
      (fun v => TreeR.ofQ (U v) + -TreeR.ofQ (U a)) F
    rw [omegaRealEnergyOn_shift]
    exact he
  approx := D.approx

theorem omegaFirstHit_pinnedSupData_decides
    (p : TreeN → Bool) (a : OmegaNode TreeN.zero)
    (D : TreeR.SupData (OmegaRealSampleEnergySet
      (omegaPinnedRationalPotential a (omegaFirstHitData p)
        ⟨𝟙, omegaFirstHitData_energyBound p⟩).potential)) :
    (∃ n, p n = true) ∨ (∀ n, p n = false) :=
  omegaFirstHit_SupData_decides p (omegaPinnedToUnpinnedEnergySupData
    (omegaFirstHitData p) a ⟨𝟙, omegaFirstHitData_energyBound p⟩ D)

theorem omegaAllPinnedRationalEnergySupData_implies_LPO
    (a : OmegaNode TreeN.zero)
    (H : ∀ (U : OmegaNode TreeN.zero → QStar)
      (hU : omegaBoundedEnergy TreeN.zero U),
      Nonempty (TreeR.SupData (OmegaRealSampleEnergySet
        (omegaPinnedRationalPotential a U hU).potential))) : TreeR.LPO := by
  intro p
  obtain ⟨D⟩ := H (omegaFirstHitData p) ⟨𝟙, omegaFirstHitData_energyBound p⟩
  exact omegaFirstHit_pinnedSupData_decides p a D

def omegaUnpinnedToPinnedEnergySupData
    (U : OmegaNode TreeN.zero → QStar) (a : OmegaNode TreeN.zero)
    (hU : omegaBoundedEnergy TreeN.zero U)
    (D : TreeR.SupData (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v)))) :
    TreeR.SupData (OmegaRealSampleEnergySet (omegaPinnedRationalPotential a U hU).potential) where
  u := D.u
  s := D.s
  mem := by
    intro k
    obtain ⟨F, hF, he⟩ := D.mem k
    refine ⟨F, hF, ?_⟩
    change D.s k = omegaRealEnergyOn
      (fun v => TreeR.ofQ (U v) + -TreeR.ofQ (U a)) F
    rw [omegaRealEnergyOn_shift]
    exact he
  upper := by
    intro k x hx
    apply D.upper k x
    obtain ⟨F, hF, he⟩ := hx
    refine ⟨F, hF, ?_⟩
    change x = omegaRealEnergyOn
      (fun v => TreeR.ofQ (U v) + -TreeR.ofQ (U a)) F at he
    rw [omegaRealEnergyOn_shift] at he
    exact he
  approx := D.approx

theorem omegaFirstHit_pinnedSupData_iff_decision
    (p : TreeN → Bool) (a : OmegaNode TreeN.zero) :
    Nonempty (TreeR.SupData (OmegaRealSampleEnergySet
      (omegaPinnedRationalPotential a (omegaFirstHitData p)
        ⟨𝟙, omegaFirstHitData_energyBound p⟩).potential)) ↔
      ((∃ n, p n = true) ∨ (∀ n, p n = false)) := by
  constructor
  · intro h
    obtain ⟨D⟩ := h
    exact omegaFirstHit_pinnedSupData_decides p a D
  · intro h
    obtain ⟨D⟩ := (omegaFirstHit_SupData_iff_decision p).mpr h
    exact ⟨omegaUnpinnedToPinnedEnergySupData (omegaFirstHitData p) a
      ⟨𝟙, omegaFirstHitData_energyBound p⟩ D⟩

theorem omegaAllFirstHit_pinnedSupData_iff_LPO (a : OmegaNode TreeN.zero) :
    (∀ p : TreeN → Bool,
      Nonempty (TreeR.SupData (OmegaRealSampleEnergySet
        (omegaPinnedRationalPotential a (omegaFirstHitData p)
          ⟨𝟙, omegaFirstHitData_energyBound p⟩).potential))) ↔ TreeR.LPO := by
  constructor
  · intro h p
    exact (omegaFirstHit_pinnedSupData_iff_decision p a).mp (h p)
  · intro h p
    exact (omegaFirstHit_pinnedSupData_iff_decision p a).mpr (h p)

end Rootless
end LocalStar
