import Rootless_Global.G222CofinalFirstHitEncoding
import Rootless_Global.G298SelectedAmplitudeSupport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFirstHit_cutCertificate_decides
    (p : TreeN → Bool) (C : OmegaCertifiedCut (omegaFirstHitData p)) :
    (∃ n, p n = true) ∨ (∀ n, p n = false) := by
  let k := TreeN.succ TreeN.zero
  let A := C.cuts (C.modulus k)
  cases omegaFirstHitData_energy_dichotomy p A with
  | inl hh => exact Or.inl hh
  | inr hz =>
      apply Or.inr
      intro n
      apply TreeR.bool_false_of_ne_true
      intro hp
      obtain ⟨v, c, he⟩ := (omegaCofinalFirstHitEncoding (fun _ => [])).hit p n hp
      change omegaEdgeCost TreeN.zero (omegaFirstHitData p) (v, c) = 𝟙 at he
      have hn : ¬ InL (v, c) A := by
        intro hin
        have hle := omegaNonnegativeSummand_le_sum A
          (omegaEdgeCost TreeN.zero (omegaFirstHitData p))
          (fun e => mul_self_nonneg (omegaEdgeDrop TreeN.zero (omegaFirstHitData p) e))
          (v, c) hin
        change omegaEdgeCost TreeN.zero (omegaFirstHitData p) (v, c) ≤
          omegaEnergyOn TreeN.zero (omegaFirstHitData p) A at hle
        rw [he, hz] at hle
        exact TOField.not_lt_of_le hle (zero_lt_one (K := QStar))
      have htail := C.tail k [(v, c)] ⟨(fun h => h.elim), trivial⟩
      change omegaPrimitiveExteriorCost (omegaFirstHitData p) A (v, c) + 𝟘 ≤ eps (K := QStar) k at htail
      rw [add_zero] at htail
      unfold omegaPrimitiveExteriorCost at htail
      rw [memB_false hn] at htail
      change omegaEdgeCost TreeN.zero (omegaFirstHitData p) (v, c) ≤ eps (K := QStar) k at htail
      rw [he] at htail
      have hlt : eps (K := QStar) k < 𝟙 := by
        change eps (K := QStar) (TreeN.succ TreeN.zero) < 𝟙
        rw [← eps_zero]
        exact eps_succ_lt TreeN.zero
      exact TOField.not_lt_of_le htail hlt

theorem omegaUniversalBoundedCutCertificate_implies_LPO
    (H : ∀ U : OmegaNode TreeN.zero → QStar,
      omegaBoundedEnergy TreeN.zero U → Nonempty (OmegaCertifiedCut U)) : TreeR.LPO := by
  intro p
  obtain ⟨C⟩ := H (omegaFirstHitData p) ⟨𝟙, omegaFirstHitData_energyBound p⟩
  exact omegaFirstHit_cutCertificate_decides p C

end Rootless
end LocalStar
