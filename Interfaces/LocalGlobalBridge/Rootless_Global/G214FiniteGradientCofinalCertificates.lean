import Rootless_Global.G211CofinalEnergyError
import Rootless_Global.G192FiniteGradientChainStabilization

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFiniteGradient_cofinal_both_moduli
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar)
    (hfinite : omegaFiniteGradient TreeN.zero g) :
    ∃ N,
      TOField.IsModulus (omegaSolvedTerminalChain anchor terminals ha hnested g).energy
        (fun _ => N) ∧
      OmegaCofinalEnergyError anchor terminals ha hnested g (fun _ => N) := by
  obtain ⟨N, E, hN⟩ :=
    omegaSolvedTerminalChain_finiteGradient_eventually_exact
      anchor terminals ha hnested hcofinal g hfinite
  refine ⟨N, ?_, ?_⟩
  · intro k n m hn hm
    rw [(hN n hn).2, (hN m hm).2, add_neg_cancel, TOField.abs_zero]
    exact eps_nonneg k
  · intro k n hn F _
    have hzero : (fun v => g v +
        -(omegaSolvedTerminalChain anchor terminals ha hnested g).potential n v) =
          (fun _ => (𝟘 : QStar)) := by
      funext v
      rw [congrFun (hN n hn).1 v, add_neg_cancel]
    change omegaEnergyOn TreeN.zero
      (fun v => g v +
        -(omegaSolvedTerminalChain anchor terminals ha hnested g).potential n v)
      F ≤ eps (K := QStar) k
    rw [hzero, omegaEnergyOn_const TreeN.zero 𝟘 F]
    exact eps_nonneg k

theorem omegaFiniteGradient_cofinal_error_exists
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar)
    (hfinite : omegaFiniteGradient TreeN.zero g) :
    ∃ μ, OmegaCofinalEnergyError anchor terminals ha hnested g μ := by
  obtain ⟨N, _, h⟩ :=
    omegaFiniteGradient_cofinal_both_moduli
      anchor terminals ha hnested hcofinal g hfinite
  exact ⟨fun _ => N, h⟩

end Rootless
end LocalStar
