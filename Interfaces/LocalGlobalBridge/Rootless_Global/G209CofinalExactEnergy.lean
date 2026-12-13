import Rootless_Global.G201CofinalTraceCompletion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaSolvedCofinal_energy_limit_exact
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN)
    (hE : TOField.IsModulus
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ)
    (pin : OmegaNode TreeN.zero) :
    ∃ L : TreeR QStar,
      TreeR.ConvergesTo
        (fun n => TreeR.ofQ ((omegaSolvedTerminalChain anchor terminals ha hnested g).energy n)) L ∧
      OmegaExactLimitPotentialEnergy (fun v => TreeR.ofQ (g v)) L := by
  let C := omegaSolvedTerminalChain anchor terminals ha hnested g
  let hm : OmegaChainPrimitiveTailMod C μ :=
    (omegaChain_energyCauchy_iff_isModulus C μ).mpr hE
  obtain ⟨L, hL, hExact⟩ := omegaChainLimitPotential_exactEnergy_exists C μ hm pin
  refine ⟨L, hL, ?_⟩
  have hp : omegaChainLimitPotential C μ hm pin =
      (fun v => TreeR.ofQ (g v) + -TreeR.ofQ (g pin)) := by
    funext v
    have h1 := omegaSolvedTerminalTrackedLimit_cofinalTrace
      anchor terminals ha hnested hcofinal g μ hE pin v
    have h2 := omegaSolvedTerminalTrackedLimit_eq_pathIntegral
      anchor terminals ha hnested g μ hE pin v
    rw [TreeR.ofQ_add, TreeR.ofQ_neg] at h1
    exact h2.symm.trans h1
  rw [hp] at hExact
  constructor
  · intro F hF
    have hh := hExact.1 F hF
    rw [omegaRealEnergyOn_shift] at hh
    exact hh
  · intro M hM
    apply hExact.2 M
    intro F hF
    rw [omegaRealEnergyOn_shift]
    exact hM F hF

theorem omegaExactLimitPotentialEnergy_unique
    (V : OmegaNode TreeN.zero → TreeR QStar) (L M : TreeR QStar)
    (hL : OmegaExactLimitPotentialEnergy V L)
    (hM : OmegaExactLimitPotentialEnergy V M) : L = M := by
  exact TreeR.le_antisymm (hL.2 M hM.1) (hM.2 L hL.1)

theorem omegaSolvedCofinal_energy_limits_independent
    (a b : OmegaNode TreeN.zero)
    (vs ws : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL a (vs n)) (hb : ∀ n, InL b (ws n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (vs n) → InL v (vs m))
    (hwnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (ws n) → InL v (ws m))
    (hcofinal : ∀ v, ∃ n, InL v (vs n))
    (hwcofinal : ∀ v, ∃ n, InL v (ws n))
    (g : OmegaNode TreeN.zero → QStar) (μ ν : TreeN → TreeN)
    (hE : TOField.IsModulus (omegaSolvedTerminalChain a vs ha hnested g).energy μ)
    (hF : TOField.IsModulus (omegaSolvedTerminalChain b ws hb hwnested g).energy ν)
    (p q : OmegaNode TreeN.zero) :
    ∃ L : TreeR QStar,
      TreeR.ConvergesTo (fun n => TreeR.ofQ ((omegaSolvedTerminalChain a vs ha hnested g).energy n)) L ∧
      TreeR.ConvergesTo (fun n => TreeR.ofQ ((omegaSolvedTerminalChain b ws hb hwnested g).energy n)) L ∧
      OmegaExactLimitPotentialEnergy (fun v => TreeR.ofQ (g v)) L := by
  obtain ⟨L, hL, hLexact⟩ := omegaSolvedCofinal_energy_limit_exact a vs ha hnested hcofinal g μ hE p
  obtain ⟨M, hM, hMexact⟩ := omegaSolvedCofinal_energy_limit_exact b ws hb hwnested hwcofinal g ν hF q
  have heq := omegaExactLimitPotentialEnergy_unique (fun v => TreeR.ofQ (g v)) L M hLexact hMexact
  rw [← heq] at hM
  exact ⟨L, hL, hM, hLexact⟩

end Rootless
end LocalStar
