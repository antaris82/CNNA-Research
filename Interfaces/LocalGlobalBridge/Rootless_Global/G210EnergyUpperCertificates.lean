import Rootless_Global.G201CofinalTraceCompletion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaChain_modulus_of_upper_certificates
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN) (upper : TreeN → QStar)
    (hupper : ∀ k n, C.energy n ≤ upper k)
    (hsharp : ∀ k, upper k ≤ C.energy (μ k) + eps (K := QStar) k) :
    TOField.IsModulus C.energy μ := by
  apply (omegaChain_scalarTailMod_iff_isModulus C μ).mp
  intro k n m hn hnm
  apply TOField.le_trans (hupper k m)
  apply TOField.le_trans (hsharp k)
  exact TOField.add_le_add_right (eps (K := QStar) k) (omegaChain_energy_mono C hn)

theorem omegaChain_primitiveTail_of_upper_certificates
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN) (upper : TreeN → QStar)
    (hupper : ∀ k n, C.energy n ≤ upper k)
    (hsharp : ∀ k, upper k ≤ C.energy (μ k) + eps (K := QStar) k) :
    OmegaChainPrimitiveTailMod C μ :=
  (omegaChain_energyCauchy_iff_isModulus C μ).mpr
    (omegaChain_modulus_of_upper_certificates C μ upper hupper hsharp)

theorem omegaSolvedTerminalChain_modulus_of_global_upper
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (upper : TreeN → QStar)
    (hupper : ∀ k, omegaEnergyBound TreeN.zero g (upper k))
    (hsharp : ∀ k, upper k ≤
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy (μ k) +
        eps (K := QStar) k) :
    TOField.IsModulus (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ := by
  apply omegaChain_modulus_of_upper_certificates
    (omegaSolvedTerminalChain anchor terminals ha hnested g) μ upper
  · intro k n
    exact omegaSolvedTerminalChain_energy_bound_of_data anchor terminals ha hnested g
      (upper k) (hupper k) n
  · exact hsharp

theorem omegaChain_nested_gap_le_certified_residual
    (C : OmegaFreeTerminalChain) (upper : QStar)
    (hupper : ∀ n, C.energy n ≤ upper)
    (n m : TreeN) (hnm : TreeN.PathLE n m) :
    ∃ G : QStar,
      OmegaExactPrimitiveEnergy TreeN.zero
        (fun v => C.potential m v + -C.potential n v) G ∧
      G ≤ upper + -C.energy n := by
  obtain ⟨G, hG, hgap⟩ := omegaChain_nested_exact_gap C hnm
  refine ⟨G, hG, ?_⟩
  apply TOField.le_of_add_le_add_left (z := C.energy n)
  rw [← hgap]
  have hcancel : C.energy n + (upper + -C.energy n) = upper := by
    rw [add_comm upper (-C.energy n), ← add_assoc, add_neg_cancel, zero_add]
  rw [hcancel]
  exact hupper m

def omegaChainUpperSharpTest
    (C : OmegaFreeTerminalChain) (upper : TreeN → QStar)
    (k n : TreeN) : Bool :=
  decide (upper k ≤ C.energy n + eps (K := QStar) k)

def omegaChainUpperFuelIndex
    (C : OmegaFreeTerminalChain) (upper : TreeN → QStar)
    (fuel : TreeN → TreeN) (k : TreeN) : TreeN :=
  TreeQ.findFirst (omegaChainUpperSharpTest C upper k) (fuel k)

theorem omegaChainUpperFuelIndex_sharp
    (C : OmegaFreeTerminalChain) (upper : TreeN → QStar)
    (fuel : TreeN → TreeN)
    (hfound : ∀ k, omegaChainUpperSharpTest C upper k (fuel k) = true) :
    ∀ k, upper k ≤ C.energy (omegaChainUpperFuelIndex C upper fuel k) + eps (K := QStar) k := by
  intro k
  have h := TreeQ.findFirst_true (hfound k)
  exact of_decide_eq_true h

theorem omegaChainUpperFuelIndex_isModulus
    (C : OmegaFreeTerminalChain) (upper : TreeN → QStar)
    (fuel : TreeN → TreeN)
    (hupper : ∀ k n, C.energy n ≤ upper k)
    (hfound : ∀ k, omegaChainUpperSharpTest C upper k (fuel k) = true) :
    TOField.IsModulus C.energy (omegaChainUpperFuelIndex C upper fuel) := by
  exact omegaChain_modulus_of_upper_certificates C
    (omegaChainUpperFuelIndex C upper fuel) upper hupper
    (omegaChainUpperFuelIndex_sharp C upper fuel hfound)

theorem omegaChainUpperFuelIndex_isModulus_of_bounded_witness
    (C : OmegaFreeTerminalChain) (upper : TreeN → QStar)
    (fuel : TreeN → TreeN)
    (hupper : ∀ k n, C.energy n ≤ upper k)
    (hfound : ∀ k, ∃ n, TreeN.PathLE n (fuel k) ∧
      upper k ≤ C.energy n + eps (K := QStar) k) :
    TOField.IsModulus C.energy (omegaChainUpperFuelIndex C upper fuel) := by
  apply omegaChainUpperFuelIndex_isModulus C upper fuel hupper
  intro k
  obtain ⟨n, hn, hsharp⟩ := hfound k
  apply decide_eq_true
  change upper k ≤ C.energy (fuel k) + eps (K := QStar) k
  exact TOField.le_trans hsharp
    (TOField.add_le_add_right (eps (K := QStar) k) (omegaChain_energy_mono C hn))

def omegaSolvedTerminalUpperFuelData
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar)
    (upper : TreeN → QStar) (fuel : TreeN → TreeN)
    (hupper : ∀ k, omegaEnergyBound TreeN.zero g (upper k))
    (hfound : ∀ k, ∃ n, TreeN.PathLE n (fuel k) ∧
      upper k ≤ (omegaSolvedTerminalChain anchor terminals ha hnested g).energy n +
        eps (K := QStar) k) : OmegaTrackedRationalEnergyData :=
  let C := omegaSolvedTerminalChain anchor terminals ha hnested g
  let μ := omegaChainUpperFuelIndex C upper fuel
  have hub : ∀ k n, C.energy n ≤ upper k := by
    intro k n
    exact omegaSolvedTerminalChain_energy_bound_of_data anchor terminals ha hnested g
      (upper k) (hupper k) n
  omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ
    (omegaChainUpperFuelIndex_isModulus_of_bounded_witness C upper fuel hub hfound)

theorem omegaSolvedTerminalUpperFuelLimit_cofinalTrace
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar)
    (upper : TreeN → QStar) (fuel : TreeN → TreeN)
    (hupper : ∀ k, omegaEnergyBound TreeN.zero g (upper k))
    (hfound : ∀ k, ∃ n, TreeN.PathLE n (fuel k) ∧
      upper k ≤ (omegaSolvedTerminalChain anchor terminals ha hnested g).energy n +
        eps (K := QStar) k) (pin v : OmegaNode TreeN.zero) :
    (omegaTrackedRationalLimit
      (omegaSolvedTerminalUpperFuelData anchor terminals ha hnested g upper fuel hupper hfound) pin).potential v =
      TreeR.ofQ (g v + -g pin) := by
  exact omegaSolvedTerminalTrackedLimit_cofinalTrace anchor terminals ha hnested hcofinal g
    (omegaChainUpperFuelIndex (omegaSolvedTerminalChain anchor terminals ha hnested g) upper fuel)
    _ pin v

theorem omegaSolvedTerminalUpperFuel_strongConverges
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar)
    (upper : TreeN → QStar) (fuel : TreeN → TreeN)
    (hupper : ∀ k, omegaEnergyBound TreeN.zero g (upper k))
    (hfound : ∀ k, ∃ n, TreeN.PathLE n (fuel k) ∧
      upper k ≤ (omegaSolvedTerminalChain anchor terminals ha hnested g).energy n +
        eps (K := QStar) k) (pin : OmegaNode TreeN.zero) :
    OmegaPinnedRealStrongConverges
      (omegaTrackedRationalStage
        (omegaSolvedTerminalUpperFuelData anchor terminals ha hnested g upper fuel hupper hfound) pin)
      (omegaTrackedRationalLimit
        (omegaSolvedTerminalUpperFuelData anchor terminals ha hnested g upper fuel hupper hfound) pin) :=
  omegaTrackedRationalLimit_strongConverges
    (omegaSolvedTerminalUpperFuelData anchor terminals ha hnested g upper fuel hupper hfound) pin

end Rootless
end LocalStar
