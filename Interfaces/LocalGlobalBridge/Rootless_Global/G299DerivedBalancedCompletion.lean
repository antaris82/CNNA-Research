import Rootless_Global.G298SelectedAmplitudeSupport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaBalancedSide_derived_global_energy
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) :
    omegaEnergyBound TreeN.zero
      (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude *
        omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙) := by
  have h := omegaBalancedSide_global_energy_scaled b z label hl
    (omegaSelectedAmplitude (TreeN.succ b) amplitude)
    (omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude)
    (omegaSelectedAmplitude_square_bound (TreeN.succ b) amplitude _
      (omegaSelectedAmplitudeSquareSum_nonneg _ amplitude)
      (omegaSelectedAmplitudeSquareSum_bound _ amplitude))
    (omegaSelectedAmplitudeSquareSum_nonneg _ amplitude)
  rw [omegaBalancedSidePotential_selectedAmplitude] at h
  exact h

theorem omegaBalancedSide_derived_certified_limit
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    omegaCertifiedCutLimit a (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (omegaBalancedSideDerivedCut b z label hl amplitude) =
    omegaPinnedRationalPotential a (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      ⟨_, omegaBalancedSide_derived_global_energy b z label hl amplitude⟩ :=
  omegaCertifiedCutLimit_identified a _ _ _

theorem omegaBalancedSide_derived_strong_free_response
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) (anchor : OmegaNode TreeN.zero) (k n : TreeN)
    (hn : TreeN.PathLE (omegaBalancedSideTailModulus b z label hl
      (omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude) k) n) :
    ∃ vs E, InL anchor vs ∧
      OmegaFiniteFreeResponse vs
        (omegaFiniteCutTruncation anchor
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
            (TreeN.succ (TreeN.succ b)) n)
          (omegaBalancedSidePotential (TreeN.succ b) z label amplitude))
        (omegaFiniteCutTruncation anchor
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
            (TreeN.succ (TreeN.succ b)) n)
          (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)) E ∧
      omegaEnergyBound TreeN.zero
        (fun v => omegaBalancedSidePotential (TreeN.succ b) z label amplitude v +
          -omegaFiniteCutTruncation anchor
            (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
              (TreeN.succ (TreeN.succ b)) n)
            (omegaBalancedSidePotential (TreeN.succ b) z label amplitude) v)
        (eps (K := QStar) k) := by
  exact omegaCutTailMod_freeResponse_strong_approximation anchor _ _
    (omegaSectorEdgeCut_nodup _ _ _) (omegaSectorEdgeCut_nested _ _ _)
    (omegaBalancedSideTailModulus b z label hl
      (omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude))
    (omegaBalancedSide_tail_derived_bound b z label hl amplitude) k n hn

theorem omegaBalancedSide_derived_harmonic_energy
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ (TreeN.succ b))
      (fun c => amplitude c.idx) = 𝟘)
    (c : Child (TreeN.succ (TreeN.succ b))) (hc : amplitude c.idx ≠ 𝟘) :
    (∃ v w : OmegaNode TreeN.zero,
      omegaBalancedSidePotential (TreeN.succ b) z label amplitude v ≠
        omegaBalancedSidePotential (TreeN.succ b) z label amplitude w) ∧
    omegaEnergyBound TreeN.zero
      (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude *
        omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙) ∧
    ∀ v : OmegaNode TreeN.zero,
      (∀ k, ¬ TreeN.PathLT k (TreeN.succ (TreeN.succ b)) →
        omegaBalancedSidePotential (TreeN.succ b) z label amplitude
          (omegaStep TreeN.zero v k) =
        omegaBalancedSidePotential (TreeN.succ b) z label amplitude v) ∧
      omegaBalancedSidePotential (TreeN.succ b) z label amplitude
          (omegaParent TreeN.zero v) +
        FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun d =>
          omegaBalancedSidePotential (TreeN.succ b) z label amplitude
            (omegaStep TreeN.zero v d.idx)) =
        (omegaNoteArity (TreeN.succ b) + 𝟙) *
          omegaBalancedSidePotential (TreeN.succ b) z label amplitude v := by
  refine ⟨⟨_, _, omegaBalancedSidePotential_nontrivial_of_amplitude
    b z label hl amplitude c hc⟩,
    omegaBalancedSide_derived_global_energy b z label hl amplitude, ?_⟩
  exact omegaBalancedSide_global_kirchhoff (TreeN.succ b) z label amplitude hbal

end Rootless
end LocalStar
