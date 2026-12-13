import Rootless_Global.G0j33LimitGradientEnergyBound

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaChainLimitDifferenceEdgeCost
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  (omegaChainLimitGradient C μ hμ e +
      -TreeR.ofQ (omegaEdgeDrop TreeN.zero (C.potential n) e)) *
    (omegaChainLimitGradient C μ hμ e +
      -TreeR.ofQ (omegaEdgeDrop TreeN.zero (C.potential n) e))

def omegaChainLimitDifferenceEnergyOn
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) (n : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) : TreeR QStar :=
  SComplex.sumRL F (omegaChainLimitDifferenceEdgeCost C μ hμ n)

theorem omegaChain_limitDifferenceEdgeCost_converges
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun m => TreeR.ofQ (omegaEdgeCost TreeN.zero
        (fun v => C.potential m v + -C.potential n v) e))
      (omegaChainLimitDifferenceEdgeCost C μ hμ n e) := by
  let q : QStar := omegaEdgeDrop TreeN.zero (C.potential n) e
  have hConst : TreeR.ConvergesTo
      (fun _ => TreeR.ofQ q) (TreeR.ofQ q) :=
    TreeR.ofQ_seq_converges (TOField.constSeq q)
  have hDrop := omegaChainLimitGradient_converges C μ hμ e
  have hDiff := TreeR.converges_add hDrop (TreeR.converges_neg hConst)
  have hProd := TreeR.converges_mul hDiff hDiff
  have hFun :
      (fun m => TreeR.ofQ (omegaEdgeCost TreeN.zero
        (fun v => C.potential m v + -C.potential n v) e)) =
      (fun m =>
        (TreeR.ofQ (omegaEdgeDrop TreeN.zero (C.potential m) e) +
          -TreeR.ofQ q) *
        (TreeR.ofQ (omegaEdgeDrop TreeN.zero (C.potential m) e) +
          -TreeR.ofQ q)) := by
    funext m
    change TreeR.ofQ
      (omegaEdgeDrop TreeN.zero
        (fun v => C.potential m v + -C.potential n v) e *
       omegaEdgeDrop TreeN.zero
        (fun v => C.potential m v + -C.potential n v) e) = _
    rw [TreeR.ofQ_mul, omegaEdgeDrop_sub_potentials,
      TreeR.ofQ_add, TreeR.ofQ_neg]
  change TreeR.ConvergesTo
    (fun m => TreeR.ofQ (omegaEdgeCost TreeN.zero
      (fun v => C.potential m v + -C.potential n v) e))
    ((omegaChainLimitGradient C μ hμ e + -TreeR.ofQ q) *
      (omegaChainLimitGradient C μ hμ e + -TreeR.ofQ q))
  rw [hFun]
  exact hProd

theorem omegaChain_limitDifferenceEnergyOn_converges
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) (n : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun m => TreeR.ofQ (omegaEnergyOn TreeN.zero
        (fun v => C.potential m v + -C.potential n v) F))
      (omegaChainLimitDifferenceEnergyOn C μ hμ n F) := by
  induction F with
  | nil =>
      change TreeR.ConvergesTo
        (fun _ => TreeR.ofQ (𝟘 : QStar)) (𝟘 : TreeR QStar)
      exact TreeR.ofQ_seq_converges (TOField.constSeq 𝟘)
  | cons e es ih =>
      have hSum := TreeR.converges_add
        (omegaChain_limitDifferenceEdgeCost_converges C μ hμ n e) ih
      have hFun :
          (fun m => TreeR.ofQ (omegaEnergyOn TreeN.zero
            (fun v => C.potential m v + -C.potential n v) (e :: es))) =
          (fun m => TreeR.ofQ (omegaEdgeCost TreeN.zero
            (fun v => C.potential m v + -C.potential n v) e) +
            TreeR.ofQ (omegaEnergyOn TreeN.zero
              (fun v => C.potential m v + -C.potential n v) es)) := by
        funext m
        change TreeR.ofQ
          (omegaEdgeCost TreeN.zero
            (fun v => C.potential m v + -C.potential n v) e +
            omegaEnergyOn TreeN.zero
              (fun v => C.potential m v + -C.potential n v) es) = _
        exact TreeR.ofQ_add _ _
      rw [hFun]
      exact hSum

theorem omegaChain_limitDifferenceEnergyOn_modulus_independent
    (C : OmegaFreeTerminalChain) (μ ν : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (hν : OmegaChainPrimitiveTailMod C ν) (n : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaChainLimitDifferenceEnergyOn C μ hμ n F =
      omegaChainLimitDifferenceEnergyOn C ν hν n F :=
  TreeR.limit_unique
    (omegaChain_limitDifferenceEnergyOn_converges C μ hμ n F)
    (omegaChain_limitDifferenceEnergyOn_converges C ν hν n F)

theorem omegaConverges_le_of_eventual_bound
    (f : TreeN → TreeR QStar) (L B : TreeR QStar)
    (hf : TreeR.ConvergesTo f L) (N : TreeN)
    (h : ∀ m, TreeN.PathLE N m → f m ≤ B) : L ≤ B := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨Nf, hfN⟩ := hf k
  let m := TreeN.maxN N Nf
  have hLow : L ≤ f m + TreeR.ofQ (eps (K := QStar) k) :=
    (hfN m (TreeN.le_maxN_right N Nf)).2
  have hUpper : f m + TreeR.ofQ (eps (K := QStar) k) ≤
      B + TreeR.ofQ (eps (K := QStar) k) :=
    TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) k))
      (h m (TreeN.le_maxN_left N Nf))
  exact TreeR.le_trans hLow hUpper

theorem omegaChain_limitDifferenceEnergyOn_le_eps
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (k n : TreeN) (hn : TreeN.PathLE (μ k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaChainLimitDifferenceEnergyOn C μ hμ n F ≤
      TreeR.ofQ (eps (K := QStar) k) := by
  apply omegaConverges_le_of_eventual_bound
    (fun m => TreeR.ofQ (omegaEnergyOn TreeN.zero
      (fun v => C.potential m v + -C.potential n v) F))
    (omegaChainLimitDifferenceEnergyOn C μ hμ n F)
    (TreeR.ofQ (eps (K := QStar) k))
    (omegaChain_limitDifferenceEnergyOn_converges C μ hμ n F) n
  intro m hnm
  exact TreeR.ofQ_le_ofQ
    (omegaChain_finiteEdgeEnergy_tail C μ hμ F hF k n m hn hnm)

def OmegaChainStrongPrimitiveLimitMod
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) : Prop :=
  ∀ k n, TreeN.PathLE (μ k) n →
    ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaChainLimitDifferenceEnergyOn C μ hμ n F ≤
        TreeR.ofQ (eps (K := QStar) k)

theorem omegaChain_strongPrimitiveLimitMod
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ) :
    OmegaChainStrongPrimitiveLimitMod C μ hμ := by
  intro k n hn F hF
  exact omegaChain_limitDifferenceEnergyOn_le_eps C μ hμ k n hn F hF

end Rootless
end LocalStar
