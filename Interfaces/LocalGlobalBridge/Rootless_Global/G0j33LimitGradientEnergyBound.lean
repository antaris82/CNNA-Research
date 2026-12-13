import Rootless_Global.G0j32GradientPathIntegration
import Foundation.RealListSums
import TreeAnalysis.ApproxClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaLimitEdgeCost
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  omegaChainLimitGradient C μ hμ e * omegaChainLimitGradient C μ hμ e

def omegaLimitEnergyOn
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (F : List (OmegaOrientedEdge TreeN.zero)) : TreeR QStar :=
  SComplex.sumRL F (omegaLimitEdgeCost C μ hμ)

theorem omegaConverges_le_of_pointwise
    (f g : TreeN → TreeR QStar) (L M : TreeR QStar)
    (hf : TreeR.ConvergesTo f L)
    (hg : TreeR.ConvergesTo g M)
    (hfg : ∀ n, f n ≤ g n) : L ≤ M := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨Nf, hfN⟩ := hf (TreeN.succ k)
  obtain ⟨Ng, hgN⟩ := hg (TreeN.succ k)
  let n := TreeN.maxN Nf Ng
  have hLower : L ≤ f n + TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) :=
    (hfN n (TreeN.le_maxN_left Nf Ng)).2
  have hUpper : g n ≤ M + TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) :=
    (hgN n (TreeN.le_maxN_right Nf Ng)).1
  have hMove : f n + TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) ≤
      g n + TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) :=
    TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) (hfg n)
  have hMove2 : g n + TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) ≤
      (M + TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) +
        TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) :=
    TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) hUpper
  have hAll := TreeR.le_trans (TreeR.le_trans hLower hMove) hMove2
  rw [add_assoc, ← TreeR.ofQ_add, eps_succ_add] at hAll
  exact hAll

theorem omegaChain_limitEdgeCost_converges
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaEdgeCost TreeN.zero (C.potential n) e))
      (omegaLimitEdgeCost C μ hμ e) := by
  have hDrop := omegaChainLimitGradient_converges C μ hμ e
  have hProd := TreeR.converges_mul hDrop hDrop
  have hFun :
      (fun n => TreeR.ofQ (omegaEdgeCost TreeN.zero (C.potential n) e)) =
      (fun n => TreeR.ofQ (omegaEdgeDrop TreeN.zero (C.potential n) e) *
        TreeR.ofQ (omegaEdgeDrop TreeN.zero (C.potential n) e)) := by
    funext n
    change TreeR.ofQ
      (omegaEdgeDrop TreeN.zero (C.potential n) e *
        omegaEdgeDrop TreeN.zero (C.potential n) e) = _
    exact TreeR.ofQ_mul _ _
  rw [hFun]
  exact hProd

theorem omegaChain_limitEnergyOn_converges
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaEnergyOn TreeN.zero (C.potential n) F))
      (omegaLimitEnergyOn C μ hμ F) := by
  induction F with
  | nil =>
      change TreeR.ConvergesTo
        (fun _ => TreeR.ofQ (𝟘 : QStar)) (𝟘 : TreeR QStar)
      exact TreeR.ofQ_seq_converges (TOField.constSeq 𝟘)
  | cons e es ih =>
      have hSum := TreeR.converges_add
        (omegaChain_limitEdgeCost_converges C μ hμ e) ih
      have hFun :
          (fun n => TreeR.ofQ
            (omegaEnergyOn TreeN.zero (C.potential n) (e :: es))) =
          (fun n => TreeR.ofQ (omegaEdgeCost TreeN.zero (C.potential n) e) +
            TreeR.ofQ (omegaEnergyOn TreeN.zero (C.potential n) es)) := by
        funext n
        change TreeR.ofQ
          (omegaEdgeCost TreeN.zero (C.potential n) e +
            omegaEnergyOn TreeN.zero (C.potential n) es) = _
        exact TreeR.ofQ_add _ _
      rw [hFun]
      exact hSum

theorem omegaChain_limitEnergyOn_modulus_independent
    (C : OmegaFreeTerminalChain) (μ ν : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (hν : OmegaChainPrimitiveTailMod C ν)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaLimitEnergyOn C μ hμ F = omegaLimitEnergyOn C ν hν F :=
  TreeR.limit_unique
    (omegaChain_limitEnergyOn_converges C μ hμ F)
    (omegaChain_limitEnergyOn_converges C ν hν F)

theorem omegaChain_limitEnergyOn_le_energyLimit
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (L : TreeR QStar)
    (hL : TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) L)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaLimitEnergyOn C μ hμ F ≤ L := by
  apply omegaConverges_le_of_pointwise
    (fun n => TreeR.ofQ (omegaEnergyOn TreeN.zero (C.potential n) F))
    (fun n => TreeR.ofQ (C.energy n))
    (omegaLimitEnergyOn C μ hμ F) L
    (omegaChain_limitEnergyOn_converges C μ hμ F) hL
  intro n
  exact TreeR.ofQ_le_ofQ ((C.optimal n).2.1 F hF)

theorem omegaChain_limitGradient_globalEnergyBound
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) :
    ∃ L : TreeR QStar,
      TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) L ∧
      ∀ F : List (OmegaOrientedEdge TreeN.zero),
        NodupL F → omegaLimitEnergyOn C μ hμ F ≤ L := by
  obtain ⟨L, hL⟩ := omegaChain_energy_real_limit_of_mod C μ hμ
  exact ⟨L, hL, fun F hF =>
    omegaChain_limitEnergyOn_le_energyLimit C μ hμ L hL F hF⟩


theorem omegaChain_limitGradient_globalEnergyBound_nonneg
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) :
    ∃ L : TreeR QStar,
      (𝟘 : TreeR QStar) ≤ L ∧
      TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) L ∧
      ∀ F : List (OmegaOrientedEdge TreeN.zero),
        NodupL F → omegaLimitEnergyOn C μ hμ F ≤ L := by
  obtain ⟨L, hL, hBound⟩ := omegaChain_limitGradient_globalEnergyBound C μ hμ
  have hNonneg : (𝟘 : TreeR QStar) ≤ L := hBound [] (by trivial)
  exact ⟨L, hNonneg, hL, hBound⟩

end Rootless
end LocalStar
