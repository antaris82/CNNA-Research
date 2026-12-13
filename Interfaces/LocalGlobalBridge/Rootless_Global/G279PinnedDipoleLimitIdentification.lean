import Rootless_Global.G276DipoleTrackedEnergyLimit
import Rootless_Global.G0j47StrongEnergyLimitUniqueness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Differences of two *anchored* rational-energy carriers have precisely
    the energy of the rational potential difference. The gauge is removed
    before comparing potentials; merely equating unpinned potentials would
    be false when the anchor value is nonzero. -/
theorem omegaPinnedRational_difference_energyOn
    (anchor : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U)
    (hV : omegaBoundedEnergy TreeN.zero V)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn
        (fun v => (omegaPinnedRationalPotential anchor U hU).potential v +
          -(omegaPinnedRationalPotential anchor V hV).potential v) F =
      TreeR.ofQ (omegaEnergyOn TreeN.zero (fun v => U v + -V v) F) := by
  have hd : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop
          (fun v => (omegaPinnedRationalPotential anchor U hU).potential v +
            -(omegaPinnedRationalPotential anchor V hV).potential v) e =
        TreeR.ofQ
          (omegaEdgeDrop TreeN.zero (fun v => U v + -V v) e) := by
    intro e
    change omegaRealEdgeDrop
      (fun v => (TreeR.ofQ (U v) + -TreeR.ofQ (U anchor)) +
        -(TreeR.ofQ (V v) + -TreeR.ofQ (V anchor))) e = _
    rw [omegaRealEdgeDrop_sub, omegaRealEdgeDrop_shift,
      omegaRealEdgeDrop_shift, omegaRealEdgeDrop_ofQ,
      omegaRealEdgeDrop_ofQ, omegaEdgeDrop_sub_potentials,
      TreeR.ofQ_add, TreeR.ofQ_neg]
  rw [← omegaRealEnergyOn_ofQ (fun v => U v + -V v) F]
  unfold omegaRealEnergyOn
  apply SComplex.sumRL_congr F
  intro e _
  unfold omegaRealEdgeCost
  rw [hd e, omegaRealEdgeDrop_ofQ (fun v => U v + -V v) e]

/-- Any nested finite-cut approximation with an explicit global exterior
    energy modulus converges strongly to the rational potential, pinned at
    the chosen anchor. No unspecified choice of a Cauchy modulus occurs. -/
theorem omegaPrimitiveCutTrackedLimit_identified
    (anchor : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U)
    (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero))
    (hnodup : ∀ n, NodupL (cuts n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ e, InL e (cuts n) → InL e (cuts m))
    (μ : TreeN → TreeN)
    (htail : OmegaPrimitiveCutTailMod U cuts μ) :
    omegaPinnedRationalPotential anchor U hU =
      omegaTrackedRationalLimit
        (omegaPrimitiveCutTrackedData anchor U cuts hnodup hnested μ htail) anchor := by
  apply omegaTrackedRationalLimit_unique_strong
    (omegaPrimitiveCutTrackedData anchor U cuts hnodup hnested μ htail) anchor
    (omegaPinnedRationalPotential anchor U hU)
  intro k
  refine ⟨μ k, ?_⟩
  intro n hn F hF
  have hC : omegaBoundedEnergy TreeN.zero
      (omegaFiniteCutTruncation anchor (cuts n) U) :=
    (omegaPrimitiveCutTrackedData anchor U cuts hnodup hnested μ htail).bounded n
  change omegaRealEnergyOn
    (fun v => (omegaPinnedRationalPotential anchor U hU).potential v +
      -(omegaPinnedRationalPotential anchor
        (omegaFiniteCutTruncation anchor (cuts n) U) hC).potential v) F ≤ _
  rw [omegaPinnedRational_difference_energyOn anchor U
    (omegaFiniteCutTruncation anchor (cuts n) U) hU hC F]
  exact TreeR.ofQ_le_ofQ
    ((omegaPrimitiveCutTailMod_strongError anchor U cuts hnodup hnested μ htail
      k n hn) F hF)

/-- The R95 dipole has *exactly* the pinned rational representative in the
    existing real tracked completion. The anchor subtraction is essential. -/
theorem omegaSectorDipoleTrackedLimit_identified
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero)
    (anchor : OmegaNode TreeN.zero) :
    omegaTrackedRationalLimit
        (omegaSectorDipoleTrackedData b z label hl anchor) anchor =
      omegaPinnedRationalPotential anchor
        (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
        ⟨omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙,
          omegaSectorDipole_global_energy_bound b z label hl⟩ := by
  exact (omegaPrimitiveCutTrackedLimit_identified anchor
    (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
    ⟨omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙,
      omegaSectorDipole_global_energy_bound b z label hl⟩
    (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
      (TreeN.succ (TreeN.succ b)))
    (omegaSectorEdgeCut_nodup _ _ _)
    (omegaSectorEdgeCut_nested _ _ _)
    (omegaMatchedSideTailModulus b z label hl 𝟙)
    (omegaSectorDipole_tail_modulus b z label hl)).symm

end Rootless
end LocalStar
