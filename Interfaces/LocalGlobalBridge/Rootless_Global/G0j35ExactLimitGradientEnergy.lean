import Rootless_Global.G0j34StrongGradientEnergyConvergence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaChain_fixedHull_energy_lower
    (C : OmegaFreeTerminalChain) (n : TreeN) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero),
      NodupL F ∧
      ∀ m, TreeN.PathLE n m →
        C.energy n ≤ omegaEnergyOn TreeN.zero (C.potential m) F := by
  obtain ⟨b, hb, D, hcover⟩ :=
    omegaFiniteTerminals_chart_exists (C.terminals n) (C.nonempty n)
  let T := FTree.hull D.terminals
  let F := mapL (omegaChartOrientedEdge D) T.edges
  let f : Word (Child b) → QStar := fun w => C.data (omegaChartVertex D w)
  refine ⟨F, omegaChartOrientedEdges_nodup D T, ?_⟩
  intro m hnm
  have hE : C.energy n = FTree.energyT T (FTree.harm T D.terminals.memB f) := by
    have hc := (omegaFiniteFreeResponse_eq_chart
      (C.terminals n) (C.nonempty n) C.data (C.potential n)
      (C.energy n) D hcover (C.optimal n)).2
    change C.energy n = FTree.energyT T (FTree.harm T D.terminals.memB f) at hc
    exact hc
  have htrace : ∀ w, InL w T.verts → D.terminals.memB w = true →
      C.potential m (omegaChartVertex D w) = f w := by
    intro w _ hw
    have ht : InL (omegaChartVertex D w) (C.terminals n) :=
      (hcover (omegaChartVertex D w)).mpr
        ⟨w, FTree.terminal_mem_list hw, rfl⟩
    exact (C.optimal m).1 _ (C.nested n m hnm _ ht)
  have hMin := FTree.harm_energy_min T
    (FTree.hull_bnonempty D.terminals) f
    (fun w => C.potential m (omegaChartVertex D w)) htrace
  calc
    C.energy n = FTree.energyT T (FTree.harm T D.terminals.memB f) := hE
    _ ≤ FTree.energyT T (fun w => C.potential m (omegaChartVertex D w)) := hMin
    _ = omegaEnergyOn TreeN.zero (C.potential m) F :=
      (omegaChartEnergy_eq D T (C.potential m)).symm

theorem omegaChain_stageEnergy_le_limitOn
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) (n : TreeN) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero),
      NodupL F ∧
      TreeR.ofQ (C.energy n) ≤ omegaLimitEnergyOn C μ hμ F := by
  obtain ⟨F, hF, hLower⟩ := omegaChain_fixedHull_energy_lower C n
  refine ⟨F, hF, ?_⟩
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨N, hConv⟩ := (omegaChain_limitEnergyOn_converges C μ hμ F) k
  let m := TreeN.maxN n N
  have hLeft : TreeR.ofQ (C.energy n) ≤
      TreeR.ofQ (omegaEnergyOn TreeN.zero (C.potential m) F) :=
    TreeR.ofQ_le_ofQ (hLower m (TreeN.le_maxN_left n N))
  have hRight : TreeR.ofQ (omegaEnergyOn TreeN.zero (C.potential m) F) ≤
      omegaLimitEnergyOn C μ hμ F + TreeR.ofQ (eps (K := QStar) k) :=
    (hConv m (TreeN.le_maxN_right n N)).1
  exact TreeR.le_trans hLeft hRight

theorem omegaChain_stageEnergy_le_globalLimitBound
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) (M : TreeR QStar)
    (hM : ∀ F : List (OmegaOrientedEdge TreeN.zero),
      NodupL F → omegaLimitEnergyOn C μ hμ F ≤ M)
    (n : TreeN) : TreeR.ofQ (C.energy n) ≤ M := by
  obtain ⟨F, hF, hLower⟩ := omegaChain_stageEnergy_le_limitOn C μ hμ n
  exact TreeR.le_trans hLower (hM F hF)

theorem omegaChain_energyLimit_le_any_globalBound
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (L : TreeR QStar)
    (hL : TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) L)
    (M : TreeR QStar)
    (hM : ∀ F : List (OmegaOrientedEdge TreeN.zero),
      NodupL F → omegaLimitEnergyOn C μ hμ F ≤ M) : L ≤ M := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨N, hConv⟩ := hL k
  have hStage : TreeR.ofQ (C.energy N) ≤ M :=
    omegaChain_stageEnergy_le_globalLimitBound C μ hμ M hM N
  have hApprox : L ≤ TreeR.ofQ (C.energy N) +
      TreeR.ofQ (eps (K := QStar) k) :=
    (hConv N (TreeN.le_refl N)).2
  exact TreeR.le_trans hApprox
    (TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) k)) hStage)

def OmegaExactLimitGradientEnergy
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) (L : TreeR QStar) : Prop :=
  (∀ F : List (OmegaOrientedEdge TreeN.zero),
    NodupL F → omegaLimitEnergyOn C μ hμ F ≤ L) ∧
  ∀ M : TreeR QStar,
    (∀ F : List (OmegaOrientedEdge TreeN.zero),
      NodupL F → omegaLimitEnergyOn C μ hμ F ≤ M) → L ≤ M

theorem omegaChain_exactLimitGradientEnergy_of_limit
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) (L : TreeR QStar)
    (hL : TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) L) :
    OmegaExactLimitGradientEnergy C μ hμ L := by
  constructor
  · intro F hF
    exact omegaChain_limitEnergyOn_le_energyLimit C μ hμ L hL F hF
  · intro M hM
    exact omegaChain_energyLimit_le_any_globalBound C μ hμ L hL M hM

theorem omegaChain_exactLimitGradientEnergy_exists
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) :
    ∃ L : TreeR QStar,
      TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) L ∧
      OmegaExactLimitGradientEnergy C μ hμ L := by
  obtain ⟨L, hL⟩ := omegaChain_energy_real_limit_of_mod C μ hμ
  exact ⟨L, hL, omegaChain_exactLimitGradientEnergy_of_limit C μ hμ L hL⟩

theorem omegaChain_exactLimitGradientEnergy_unique
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) (L M : TreeR QStar)
    (hL : OmegaExactLimitGradientEnergy C μ hμ L)
    (hM : OmegaExactLimitGradientEnergy C μ hμ M) : L = M := by
  exact TreeR.le_antisymm (hL.2 M hM.1) (hM.2 L hL.1)

theorem omegaChain_exactLimitGradientEnergy_modulus_independent
    (C : OmegaFreeTerminalChain) (μ ν : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (hν : OmegaChainPrimitiveTailMod C ν)
    (L M : TreeR QStar)
    (hL : OmegaExactLimitGradientEnergy C μ hμ L)
    (hM : OmegaExactLimitGradientEnergy C ν hν M) : L = M := by
  apply TreeR.le_antisymm
  · apply hL.2
    intro F hF
    rw [omegaChain_limitEnergyOn_modulus_independent C μ ν hμ hν F]
    exact hM.1 F hF
  · apply hM.2
    intro F hF
    rw [← omegaChain_limitEnergyOn_modulus_independent C μ ν hμ hν F]
    exact hL.1 F hF

end Rootless
end LocalStar
