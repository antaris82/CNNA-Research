import Rootless_Global.G187SolverCompletionBridge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaSolvedTerminalChain_finiteGradient_eventually_exact
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar)
    (hfinite : omegaFiniteGradient TreeN.zero g) :
    ∃ N E, ∀ n, TreeN.PathLE N n →
      (omegaSolvedTerminalChain anchor terminals ha hnested g).potential n = g ∧
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy n = E := by
  obtain ⟨seed, E, _, hfree⟩ :=
    (omegaFiniteGradient_iff_primitiveNonemptyResponse anchor g).mp hfinite
  obtain ⟨N, hN⟩ := omegaNestedCofinalTerminals_coverFinite
    terminals hnested hcofinal seed
  refine ⟨N, E, ?_⟩
  intro n hn
  have href : OmegaFiniteFreeResponse (terminals n) g g E :=
    omegaFiniteFreeResponse_refines_trace seed (terminals n)
      (hN n hn) g g E hfree
  exact omegaFiniteFreeResponse_unique_independent
    anchor (terminals n) (ha n) g
    (omegaFiniteFreeResponse_solve_data anchor (terminals n) (ha n) g).1
    g (omegaFiniteFreeResponse_solve_data anchor (terminals n) (ha n) g).2.1 E
    (omegaFiniteFreeResponse_solve_data_correct anchor (terminals n) (ha n) g) href

theorem omegaSolvedTerminalChain_finiteGradient_modulus_from_stabilization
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
  obtain ⟨N, E, hN⟩ := omegaSolvedTerminalChain_finiteGradient_eventually_exact
    anchor terminals ha hnested hcofinal g hfinite
  refine ⟨N, ?_⟩
  intro k n m hn hm
  rw [(hN n hn).2, (hN m hm).2, add_neg_cancel, TOField.abs_zero]
  exact TOField.eps_nonneg k

end Rootless
end LocalStar
