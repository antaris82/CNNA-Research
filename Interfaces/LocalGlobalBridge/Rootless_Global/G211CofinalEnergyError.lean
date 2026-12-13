import Rootless_Global.G201CofinalTraceCompletion
import Rootless_Global.G156InterfaceGluing

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaCofinalEnergyError
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN) : Prop :=
  ∀ k n, TreeN.PathLE (μ k) n →
    omegaEnergyBound TreeN.zero
      (fun v => g v + -(omegaSolvedTerminalChain anchor terminals ha hnested g).potential n v)
      (eps (K := QStar) k)

theorem omegaSolvedTerminal_modulus_error
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hE : TOField.IsModulus (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ) :
    OmegaCofinalEnergyError anchor terminals ha hnested g μ := by
  intro k n hn F hF
  let C := omegaSolvedTerminalChain anchor terminals ha hnested g
  obtain ⟨N,hN⟩ := omegaNestedCofinalTerminals_coverFinite terminals hnested hcofinal
    (omegaRegionEndpoints TreeN.zero F)
  let m := TreeN.maxN n N
  have hnm : TreeN.PathLE n m := TreeN.le_maxN_left n N
  have hNm : TreeN.PathLE N m := TreeN.le_maxN_right n N
  have hm : ∀ x, InL x (omegaRegionEndpoints TreeN.zero F) → C.potential m x = g x := by
    intro x hx
    exact (omegaFiniteFreeResponse_solve_data_correct anchor (terminals m) (ha m) g).1 x (hN m hNm x hx)
  have hEq : omegaEnergyOn TreeN.zero (fun v => g v + -C.potential n v) F =
      omegaEnergyOn TreeN.zero (fun v => C.potential m v + -C.potential n v) F := by
    apply omegaEnergyOn_endpoints_congr
    intro e he
    constructor
    · rw [hm e.1 (omegaRegionEndpoints_left TreeN.zero F e he)]
    · rw [hm (omegaStep TreeN.zero e.1 e.2) (omegaRegionEndpoints_right TreeN.zero F e he)]
  rw [hEq]
  exact omegaChain_finiteEdgeEnergy_tail C μ
    ((omegaChain_energyCauchy_iff_isModulus C μ).mpr hE) F hF k n m hn hnm

theorem omegaSolvedTerminal_error_generalCauchy
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (h : OmegaCofinalEnergyError anchor terminals ha hnested g μ) :
    OmegaGeneralEnergyCauchy (omegaSolvedTerminalChain anchor terminals ha hnested g).potential
      (fun k => μ (TreeN.succ (TreeN.succ k))) := by
  intro k n m hn hm F hF
  let C := omegaSolvedTerminalChain anchor terminals ha hnested g
  let A : OmegaNode TreeN.zero → QStar := fun v => C.potential n v + -g v
  let B : OmegaNode TreeN.zero → QStar := fun v => g v + -C.potential m v
  have hEq : (fun v => A v + B v) = (fun v => C.potential n v + -C.potential m v) := by
    funext v
    change (C.potential n v + -g v) + (g v + -C.potential m v) = _
    rw [← add_assoc, LocalStar.sub_add_cancel']
  have hA : omegaEnergyOn TreeN.zero A F ≤ eps (K := QStar) (TreeN.succ (TreeN.succ k)) := by
    change omegaEnergyOn TreeN.zero (fun v => C.potential n v + -g v) F ≤ _
    rw [omegaEnergyOn_difference_reverse]
    exact h (TreeN.succ (TreeN.succ k)) n hn F hF
  have hB : omegaEnergyOn TreeN.zero B F ≤ eps (K := QStar) (TreeN.succ (TreeN.succ k)) :=
    h (TreeN.succ (TreeN.succ k)) m hm F hF
  have htri := omegaGeneral_energyOn_triangle A B F
  rw [hEq] at htri
  have hsum := TOField.add_le_add
    (TOField.mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg hA)
    (TOField.mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg hB)
  have heps : omegaGeneralTwo * eps (K := QStar) (TreeN.succ (TreeN.succ k)) +
      omegaGeneralTwo * eps (K := QStar) (TreeN.succ (TreeN.succ k)) = eps k := by
    unfold omegaGeneralTwo
    rw [LocalStar.two_mul', eps_succ_add, eps_succ_add]
  rw [heps] at hsum
  exact TOField.le_trans htri hsum

theorem omegaSolvedTerminal_error_modulus
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (h : OmegaCofinalEnergyError anchor terminals ha hnested g μ) :
    TOField.IsModulus (omegaSolvedTerminalChain anchor terminals ha hnested g).energy
      (fun k => μ (TreeN.succ (TreeN.succ k))) := by
  let C := omegaSolvedTerminalChain anchor terminals ha hnested g
  let ν : TreeN → TreeN := fun k => μ (TreeN.succ (TreeN.succ k))
  have hC := omegaSolvedTerminal_error_generalCauchy anchor terminals ha hnested g μ h
  apply (omegaChain_energyCauchy_iff_isModulus C ν).mp
  intro k n m hn hnm
  obtain ⟨G,hG,_⟩ := omegaChain_nested_exact_gap C hnm
  refine ⟨G,hG,?_⟩
  apply hG.2
  intro F hF
  rw [omegaEnergyOn_difference_reverse]
  exact hC k n m hn (TreeN.le_trans hn hnm) F hF

theorem omegaSolvedTerminal_modulus_iff_energyError
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar) :
    (∃ μ, TOField.IsModulus (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ) ↔
    (∃ μ, OmegaCofinalEnergyError anchor terminals ha hnested g μ) := by
  constructor
  · intro h
    obtain ⟨μ,hμ⟩ := h
    exact ⟨μ, omegaSolvedTerminal_modulus_error anchor terminals ha hnested hcofinal g μ hμ⟩
  · intro h
    obtain ⟨μ,hμ⟩ := h
    exact ⟨(fun k => μ (TreeN.succ (TreeN.succ k))),
      omegaSolvedTerminal_error_modulus anchor terminals ha hnested g μ hμ⟩

theorem omegaSolvedTerminal_error_data_bounded
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (h : OmegaCofinalEnergyError anchor terminals ha hnested g μ) :
    omegaBoundedEnergy TreeN.zero g := by
  let C := omegaSolvedTerminalChain anchor terminals ha hnested g
  let n := μ TreeN.zero
  let A : OmegaNode TreeN.zero → QStar := fun v => g v + -C.potential n v
  let B := C.potential n
  refine ⟨omegaGeneralTwo * eps (K := QStar) TreeN.zero + omegaGeneralTwo * C.energy n, ?_⟩
  intro F hF
  have hEq : (fun v => A v + B v) = g := by
    funext v
    change (g v + -C.potential n v) + C.potential n v = g v
    exact LocalStar.sub_add_cancel' _ _
  have htri := omegaGeneral_energyOn_triangle A B F
  rw [hEq] at htri
  have hn : TreeN.PathLE (μ TreeN.zero) n := TreeN.le_refl n
  have hA : omegaEnergyOn TreeN.zero A F ≤ eps (K := QStar) TreeN.zero :=
    h TreeN.zero n hn F hF
  have hB : omegaEnergyOn TreeN.zero B F ≤ C.energy n := (C.optimal n).2.1 F hF
  exact TOField.le_trans htri (TOField.add_le_add
    (TOField.mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg hA)
    (TOField.mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg hB))

end Rootless
end LocalStar
