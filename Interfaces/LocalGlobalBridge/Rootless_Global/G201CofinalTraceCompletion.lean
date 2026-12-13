import Rootless_Global.G187SolverCompletionBridge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaSolvedTerminalTrackedLimit_cofinalTrace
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
    (pin v : OmegaNode TreeN.zero) :
    (omegaTrackedRationalLimit
      (omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ hE) pin).potential v =
      TreeR.ofQ (g v + -g pin) := by
  let T := omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ hE
  have hcon := omegaGeneralLimitPotential_converges T.potential T.modulus T.cauchy pin v
  have hevent : ∃ N, ∀ n, TreeN.PathLE N n →
      T.potential n v = g v ∧ T.potential n pin = g pin := by
    obtain ⟨i, hi⟩ := hcofinal v
    obtain ⟨j, hj⟩ := hcofinal pin
    refine ⟨TreeN.maxN i j, ?_⟩
    intro n hn
    have hv : InL v (terminals n) := hnested i n (TreeN.le_of_maxN_le_left hn) v hi
    have hp : InL pin (terminals n) := hnested j n (TreeN.le_of_maxN_le_right hn) pin hj
    exact ⟨(omegaFiniteFreeResponse_solve_data_correct anchor (terminals n) (ha n) g).1 v hv,
      (omegaFiniteFreeResponse_solve_data_correct anchor (terminals n) (ha n) g).1 pin hp⟩
  obtain ⟨N, hN⟩ := hevent
  have hconstant : TreeR.ConvergesTo
      (fun n => TreeR.ofQ (T.potential n v + -T.potential n pin))
      (TreeR.ofQ (g v + -g pin)) := by
    intro k
    refine ⟨N, ?_⟩
    intro n hn
    change TreeR.ofQ (T.potential n v + -T.potential n pin) ≤
      TreeR.ofQ (g v + -g pin) + TreeR.ofQ (eps (K := QStar) k) ∧
      TreeR.ofQ (g v + -g pin) ≤
      TreeR.ofQ (T.potential n v + -T.potential n pin) + TreeR.ofQ (eps (K := QStar) k)
    rw [(hN n hn).1, (hN n hn).2]
    exact TreeR.rclose_self _ (eps (K := QStar) k) (eps_nonneg (K := QStar) k)
  exact (TreeR.limit_unique hcon hconstant)

theorem omegaSolvedTerminalChain_energy_bound_of_data
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hM : omegaEnergyBound TreeN.zero g M) :
    ∀ n, (omegaSolvedTerminalChain anchor terminals ha hnested g).energy n ≤ M := by
  intro n
  exact (omegaFiniteFreeResponse_solve_data_correct anchor (terminals n) (ha n) g).2.2
    g M (fun _ _ => rfl) hM

theorem omegaSolvedTerminalChain_energy_mono_and_bounded
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (g : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hM : omegaEnergyBound TreeN.zero g M) :
    (∀ n m, TreeN.PathLE n m →
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy n ≤
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy m) ∧
    (∀ n, (omegaSolvedTerminalChain anchor terminals ha hnested g).energy n ≤ M) := by
  constructor
  · intro n m hnm
    exact omegaChain_energy_mono (omegaSolvedTerminalChain anchor terminals ha hnested g) hnm
  · exact omegaSolvedTerminalChain_energy_bound_of_data anchor terminals ha hnested g M hM

theorem omegaSolvedTerminalTrackedLimit_cofinalRealEnergy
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
    OmegaRealBoundedEnergy (fun v => TreeR.ofQ (g v + -g pin)) := by
  have hb := (omegaTrackedRationalLimit
    (omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ hE) pin).finiteEnergy
  have hp : (omegaTrackedRationalLimit
      (omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ hE) pin).potential =
      (fun v => TreeR.ofQ (g v + -g pin)) := by
    funext v
    exact omegaSolvedTerminalTrackedLimit_cofinalTrace anchor terminals ha hnested hcofinal g μ hE pin v
  rw [hp] at hb
  exact hb

theorem omegaSolvedTerminalTrackedLimit_cofinal_eq_data
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar)
    (hg : omegaBoundedEnergy TreeN.zero g)
    (μ : TreeN → TreeN)
    (hE : TOField.IsModulus
      (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ)
    (pin : OmegaNode TreeN.zero) :
    omegaTrackedRationalLimit
      (omegaSolvedTerminalTrackedData anchor terminals ha hnested g μ hE) pin =
      omegaPinnedRationalPotential pin g hg := by
  apply omegaPinnedReal_ext
  intro v
  rw [omegaSolvedTerminalTrackedLimit_cofinalTrace anchor terminals ha hnested hcofinal g μ hE pin v]
  change TreeR.ofQ (g v + -g pin) = TreeR.ofQ (g v) + -TreeR.ofQ (g pin)
  rw [TreeR.ofQ_add, TreeR.ofQ_neg]

theorem omegaSolvedTerminalTrackedLimit_cofinal_independent
    (a b : OmegaNode TreeN.zero)
    (vs ws : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL a (vs n)) (hb : ∀ n, InL b (ws n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (vs n) → InL v (vs m))
    (hwnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (ws n) → InL v (ws m))
    (hcofinal : ∀ v, ∃ n, InL v (vs n))
    (hwcofinal : ∀ v, ∃ n, InL v (ws n))
    (g : OmegaNode TreeN.zero → QStar)
    (μ ν : TreeN → TreeN)
    (hE : TOField.IsModulus (omegaSolvedTerminalChain a vs ha hnested g).energy μ)
    (hF : TOField.IsModulus (omegaSolvedTerminalChain b ws hb hwnested g).energy ν)
    (pin : OmegaNode TreeN.zero) :
    omegaTrackedRationalLimit (omegaSolvedTerminalTrackedData a vs ha hnested g μ hE) pin =
    omegaTrackedRationalLimit (omegaSolvedTerminalTrackedData b ws hb hwnested g ν hF) pin := by
  apply omegaPinnedReal_ext
  intro v
  rw [omegaSolvedTerminalTrackedLimit_cofinalTrace a vs ha hnested hcofinal g μ hE pin v,
    omegaSolvedTerminalTrackedLimit_cofinalTrace b ws hb hwnested hwcofinal g ν hF pin v]

theorem omegaSolvedTerminalTrackedLimit_cofinalRationalEnergy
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
    omegaBoundedEnergy TreeN.zero g := by
  have hb := omegaSolvedTerminalTrackedLimit_cofinalRealEnergy
    anchor terminals ha hnested hcofinal g μ hE pin
  have he : (fun v => TreeR.ofQ (g v + -g pin)) =
      (fun v => TreeR.ofQ (g v) + -TreeR.ofQ (g pin)) := by
    funext v
    rw [TreeR.ofQ_add, TreeR.ofQ_neg]
  rw [he] at hb
  obtain ⟨M, hM⟩ := hb
  obtain ⟨N, hN⟩ := TreeR.archimedean M
  refine ⟨natCast N, ?_⟩
  intro F hF
  have h := hM F hF
  rw [omegaRealEnergyOn_shift, omegaRealEnergyOn_ofQ] at h
  apply TreeR.le_of_ofQ_le
  exact TreeR.le_trans h (TreeR.le_of_lt hN)

end Rootless
end LocalStar
