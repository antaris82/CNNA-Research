import Rootless_Global.G172ConstructiveFiniteOmegaSolver
import Rootless_Global.G0j60SchurChainCompletionIdentification
import Rootless_Global.G112FiniteGradientFreeResponse

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaSolvedTerminalChain
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar) : OmegaFreeTerminalChain where
  terminals := terminals
  data := g
  potential := fun n => (omegaFiniteFreeResponse_solve_data anchor
    (terminals n) (ha n) g).1
  energy := fun n => (omegaFiniteFreeResponse_solve_data anchor
    (terminals n) (ha n) g).2.1
  nonempty := fun n => ⟨anchor, ha n⟩
  nested := hnested
  optimal := fun n => omegaFiniteFreeResponse_solve_data_correct
    anchor (terminals n) (ha n) g

def omegaSolvedTerminalTrackedData
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN)
    (hE : TOField.IsModulus
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ) :
    OmegaTrackedRationalEnergyData :=
  omegaChainTrackedRationalData_of_scalarMod
    (omegaSolvedTerminalChain anchor terminals ha hnested g) μ hE

theorem omegaSolvedTerminalTrackedData_strongConverges
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN)
    (hE : TOField.IsModulus
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ)
    (pin : OmegaNode TreeN.zero) :
    OmegaPinnedRealStrongConverges
      (omegaTrackedRationalStage
        (omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ hE) pin)
      (omegaTrackedRationalLimit
        (omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ hE) pin) :=
  omegaTrackedRationalLimit_strongConverges
    (omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ hE) pin

theorem omegaSolvedTerminalTrackedLimit_eq_pathIntegral
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN)
    (hE : TOField.IsModulus
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ)
    (pin v : OmegaNode TreeN.zero) :
    (omegaTrackedRationalLimit
      (omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ hE) pin).potential v =
    omegaChainLimitPotential (omegaSolvedTerminalChain anchor terminals ha hnested g) μ
      ((omegaChain_energyCauchy_iff_isModulus
        (omegaSolvedTerminalChain anchor terminals ha hnested g) μ).mpr hE) pin v :=
  omegaChain_trackedLimit_eq_pathIntegral
    (omegaSolvedTerminalChain anchor terminals ha hnested g) μ
    ((omegaChain_energyCauchy_iff_isModulus
      (omegaSolvedTerminalChain anchor terminals ha hnested g) μ).mpr hE) pin v


theorem omegaSolvedTerminalChain_of_alreadyFree
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar)
    (seed : List (OmegaNode TreeN.zero))
    (hsub : ∀ n v, InL v seed → InL v (terminals n))
    (E : QStar) (hfree : OmegaFiniteFreeResponse seed g g E) :
    ∀ n, (omegaSolvedTerminalChain anchor terminals ha hnested g).potential n = g ∧
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy n = E := by
  intro n
  have href : OmegaFiniteFreeResponse (terminals n) g g E :=
    omegaFiniteFreeResponse_refines_trace seed (terminals n) (hsub n) g g E hfree
  exact omegaFiniteFreeResponse_unique_independent
    anchor (terminals n) (ha n) g
    (omegaFiniteFreeResponse_solve_data anchor (terminals n) (ha n) g).1
    g (omegaFiniteFreeResponse_solve_data anchor (terminals n) (ha n) g).2.1 E
    (omegaFiniteFreeResponse_solve_data_correct anchor (terminals n) (ha n) g) href

theorem omegaSolvedTerminalChain_of_alreadyFree_modulus
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar)
    (seed : List (OmegaNode TreeN.zero))
    (hsub : ∀ n v, InL v seed → InL v (terminals n))
    (E : QStar) (hfree : OmegaFiniteFreeResponse seed g g E) :
    TOField.IsModulus (omegaSolvedTerminalChain anchor terminals ha hnested g).energy
      (fun _ => TreeN.zero) := by
  intro k n m _ _
  have hn := (omegaSolvedTerminalChain_of_alreadyFree
    anchor terminals ha hnested g seed hsub E hfree n).2
  have hm := (omegaSolvedTerminalChain_of_alreadyFree
    anchor terminals ha hnested g seed hsub E hfree m).2
  rw [hn, hm, add_neg_cancel, TOField.abs_zero]
  exact TOField.eps_nonneg k


theorem omegaSolvedTerminalChain_eventuallyFree_modulus
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar)
    (seed : List (OmegaNode TreeN.zero))
    (N : TreeN)
    (hsub : ∀ n, TreeN.PathLE N n →
      ∀ v, InL v seed → InL v (terminals n))
    (E : QStar) (hfree : OmegaFiniteFreeResponse seed g g E) :
    TOField.IsModulus (omegaSolvedTerminalChain anchor terminals ha hnested g).energy
      (fun _ => N) := by
  intro k n m hn hm
  have henergy : ∀ i, TreeN.PathLE N i →
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy i = E := by
    intro i hi
    have href : OmegaFiniteFreeResponse (terminals i) g g E :=
      omegaFiniteFreeResponse_refines_trace seed (terminals i) (hsub i hi) g g E hfree
    exact (omegaFiniteFreeResponse_unique_independent
      anchor (terminals i) (ha i) g
      (omegaFiniteFreeResponse_solve_data anchor (terminals i) (ha i) g).1
      g (omegaFiniteFreeResponse_solve_data anchor (terminals i) (ha i) g).2.1 E
      (omegaFiniteFreeResponse_solve_data_correct anchor (terminals i) (ha i) g) href).2
  rw [henergy n hn, henergy m hm, add_neg_cancel, TOField.abs_zero]
  exact TOField.eps_nonneg k


theorem omegaNestedCofinalTerminals_coverFinite
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (seed : List (OmegaNode TreeN.zero)) :
    ∃ N, ∀ n, TreeN.PathLE N n →
      ∀ v, InL v seed → InL v (terminals n) := by
  induction seed with
  | nil =>
      refine ⟨TreeN.zero, ?_⟩
      intro n hn v hv
      exact False.elim hv
  | cons a tail ih =>
      obtain ⟨i, hi⟩ := hcofinal a
      obtain ⟨j, hj⟩ := ih
      refine ⟨TreeN.maxN i j, ?_⟩
      intro n hn v hv
      have hin : TreeN.PathLE i n := TreeN.le_of_maxN_le_left hn
      have hjn : TreeN.PathLE j n := TreeN.le_of_maxN_le_right hn
      cases hv with
      | inl h =>
          subst v
          exact hnested i n hin a hi
      | inr h => exact hj n hjn v h

theorem omegaSolvedTerminalChain_finiteGradient_has_modulus
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar)
    (hfinite : omegaFiniteGradient TreeN.zero g) :
    ∃ N, TOField.IsModulus
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy
      (fun _ => N) := by
  obtain ⟨seed, E, _, hfree⟩ :=
    (omegaFiniteGradient_iff_primitiveNonemptyResponse anchor g).mp hfinite
  obtain ⟨N, hN⟩ := omegaNestedCofinalTerminals_coverFinite
    terminals hnested hcofinal seed
  exact ⟨N, omegaSolvedTerminalChain_eventuallyFree_modulus
    anchor terminals ha hnested g seed N hN E hfree⟩

end Rootless
end LocalStar
