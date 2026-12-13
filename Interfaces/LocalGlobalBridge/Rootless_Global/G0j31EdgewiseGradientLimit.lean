import Rootless_Global.G0j30EnergyCauchyCriterion
import Foundation.OrderEstimates

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaEdgeDrop_sub_potentials (axis : TreeN)
    (U V : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis) :
    omegaEdgeDrop axis (fun v => U v + -V v) e =
      omegaEdgeDrop axis U e + -omegaEdgeDrop axis V e := by
  have hNeg : (fun v => -V v) = omegaScale axis (-𝟙) V := by
    funext v
    change -V v = (-𝟙) * V v
    rw [neg_mul, one_mul]
  have hDropNeg : omegaEdgeDrop axis (fun v => -V v) e =
      (-𝟙) * omegaEdgeDrop axis V e := by
    calc
      omegaEdgeDrop axis (fun v => -V v) e =
          omegaEdgeDrop axis (omegaScale axis (-𝟙) V) e :=
        congrArg (fun P : OmegaNode axis → QStar => omegaEdgeDrop axis P e) hNeg
      _ = (-𝟙) * omegaEdgeDrop axis V e :=
        omegaEdgeDrop_scale axis (-𝟙) V e
  calc
    omegaEdgeDrop axis (fun v => U v + -V v) e =
        omegaEdgeDrop axis U e + omegaEdgeDrop axis (fun v => -V v) e :=
      omegaEdgeDrop_add_potentials axis U (fun v => -V v) e
    _ = omegaEdgeDrop axis U e + ((-𝟙) * omegaEdgeDrop axis V e) :=
      congrArg (fun a : QStar => omegaEdgeDrop axis U e + a) hDropNeg
    _ = omegaEdgeDrop axis U e + -omegaEdgeDrop axis V e := by
      rw [neg_mul, one_mul]

theorem omegaChain_finiteEdgeEnergy_tail
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hnd : NodupL F)
    (k n m : TreeN) (hn : TreeN.PathLE (μ k) n)
    (hnm : TreeN.PathLE n m) :
    omegaEnergyOn TreeN.zero
      (fun v => C.potential m v + -C.potential n v) F ≤ eps (K := QStar) k := by
  obtain ⟨G, hG, hLe⟩ := hμ k n m hn hnm
  exact TOField.le_trans (hG.1 F hnd) hLe

theorem omegaChain_edgeDrop_sq_tail
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (e : OmegaOrientedEdge TreeN.zero)
    (k n m : TreeN) (hn : TreeN.PathLE (μ (k + k)) n)
    (hnm : TreeN.PathLE n m) :
    (omegaEdgeDrop TreeN.zero (C.potential m) e +
        -omegaEdgeDrop TreeN.zero (C.potential n) e) *
      (omegaEdgeDrop TreeN.zero (C.potential m) e +
        -omegaEdgeDrop TreeN.zero (C.potential n) e) ≤
      eps (K := QStar) k * eps k := by
  obtain ⟨G, hG, hLe⟩ := hμ (k + k) n m hn hnm
  have hCost := omegaEnergyBound_edge TreeN.zero
    (fun v => C.potential m v + -C.potential n v) G hG.1 e
  change (omegaEdgeDrop TreeN.zero
      (fun v => C.potential m v + -C.potential n v) e) *
    (omegaEdgeDrop TreeN.zero
      (fun v => C.potential m v + -C.potential n v) e) ≤ G at hCost
  rw [omegaEdgeDrop_sub_potentials] at hCost
  rw [← eps_add k k]
  exact TOField.le_trans hCost hLe

theorem omegaChain_edgeDrop_modulus
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (e : OmegaOrientedEdge TreeN.zero) :
    TOField.IsModulus (fun n => omegaEdgeDrop TreeN.zero (C.potential n) e)
      (fun k => μ (k + k)) := by
  intro k n m hn hm
  have htotal : TreeN.PathLE n m ∨ TreeN.PathLE m n := by
    cases TreeN.le_or_lt n m with
    | inl hnm => exact Or.inl hnm
    | inr hmn => exact Or.inr (TreeN.le_of_lt hmn)
  cases htotal with
  | inl hnm =>
      have hs := omegaChain_edgeDrop_sq_tail C μ hμ e k n m hn hnm
      have ha := Energy.abs_le_of_sq_le (eps_nonneg (K := QStar) k) hs
      calc
        abs (omegaEdgeDrop TreeN.zero (C.potential n) e +
            -omegaEdgeDrop TreeN.zero (C.potential m) e) =
          abs (-(omegaEdgeDrop TreeN.zero (C.potential m) e +
            -omegaEdgeDrop TreeN.zero (C.potential n) e)) := by
          rw [CRing.neg_sub']
        _ = abs (omegaEdgeDrop TreeN.zero (C.potential m) e +
            -omegaEdgeDrop TreeN.zero (C.potential n) e) := TOField.abs_neg _
        _ ≤ eps (K := QStar) k := ha
  | inr hmn =>
      have hs := omegaChain_edgeDrop_sq_tail C μ hμ e k m n hm hmn
      exact Energy.abs_le_of_sq_le (eps_nonneg (K := QStar) k) hs

def omegaChainEdgeCSeq
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (e : OmegaOrientedEdge TreeN.zero) : TOField.CSeq QStar :=
  ⟨fun n => omegaEdgeDrop TreeN.zero (C.potential n) e,
    (fun k => μ (k + k)), omegaChain_edgeDrop_modulus C μ hμ e⟩

def omegaChainLimitGradient
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) :
    OmegaOrientedEdge TreeN.zero → TreeR QStar :=
  fun e => TreeR.mkR (omegaChainEdgeCSeq C μ hμ e)

theorem omegaChainLimitGradient_converges
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaEdgeDrop TreeN.zero (C.potential n) e))
      (omegaChainLimitGradient C μ hμ e) :=
  TreeR.ofQ_seq_converges (omegaChainEdgeCSeq C μ hμ e)

theorem omegaChainLimitGradient_independent_modulus
    (C : OmegaFreeTerminalChain)
    (μ ν : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (hν : OmegaChainPrimitiveTailMod C ν)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaChainLimitGradient C μ hμ e = omegaChainLimitGradient C ν hν e :=
  TreeR.limit_unique
    (omegaChainLimitGradient_converges C μ hμ e)
    (omegaChainLimitGradient_converges C ν hν e)

end Rootless
end LocalStar
