import Bridge.MarkedForm.ActualMarkedResponse
import ConsolidatedR73.HilbertBridges
-- CL-58 (claim 60f39f09b1884627890c7d6deee1fb9c): accepted candidate MarkedResponseTransport.lean, body verbatim; integrated as comparison module Bridge.MarkedForm.MarkedResponseTransport.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.MarkedStabilizer

open LocalStar LocalStar.Rootless Energy CSR CRing TField TOField
open Matrix
open scoped Matrix

noncomputable section

def rebasedChartEmbed (o p : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (ρ : R248Word b) (x : ChartIndex → ℝ) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_rebase o p (actualChartEmbed o b c ρ x)

theorem rebasedChart_reflection (o p : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (x : ChartIndex → ℝ) :
    omegaHaarCompletion_reflection p (actualChartCut o b c ρ) (rebasedChartEmbed o p b c ρ x) =
      rebasedChartEmbed o p b c ρ (mark *ᵥ x) := by
  unfold rebasedChartEmbed
  rw [← omegaHaarCompletion_reflection_rebase, actualChart_reflection]

theorem rebasedChart_positive (o p : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (x y : ChartIndex → ℝ) :
    omegaHaarCompletion_pair p (rebasedChartEmbed o p b c ρ x) (rebasedChartEmbed o p b c ρ y) =
      omegaHaarCompletion_pair o (actualChartEmbed o b c ρ x) (actualChartEmbed o b c ρ y) :=
  r73_haarPair_rebase _ _ _ _

theorem rebasedChart_signed (o p : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (x y : ChartIndex → ℝ) :
    r176TwistedPair p (omegaHaarCompletion_reflection p (actualChartCut o b c ρ))
      (rebasedChartEmbed o p b c ρ x) (rebasedChartEmbed o p b c ρ y) =
    r176TwistedPair o (omegaHaarCompletion_reflection o (actualChartCut o b c ρ))
      (actualChartEmbed o b c ρ x) (actualChartEmbed o b c ρ y) := by
  unfold r176TwistedPair rebasedChartEmbed
  rw [← omegaHaarCompletion_reflection_rebase,r73_haarPair_rebase]

theorem rebase_preserver_iff (o p : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (A : ChartMatrix) :
    ((∀ x y,
      omegaHaarCompletion_pair p (rebasedChartEmbed o p b c ρ (A *ᵥ x))
        (rebasedChartEmbed o p b c ρ (A *ᵥ y)) =
      omegaHaarCompletion_pair p (rebasedChartEmbed o p b c ρ x) (rebasedChartEmbed o p b c ρ y)) ∧
     (∀ x y,
      r176TwistedPair p (omegaHaarCompletion_reflection p (actualChartCut o b c ρ))
        (rebasedChartEmbed o p b c ρ (A *ᵥ x)) (rebasedChartEmbed o p b c ρ (A *ᵥ y)) =
      r176TwistedPair p (omegaHaarCompletion_reflection p (actualChartCut o b c ρ))
        (rebasedChartEmbed o p b c ρ x) (rebasedChartEmbed o p b c ρ y))) ↔
      ActualPreserver o b c ρ A := by
  simp only [rebasedChart_positive, rebasedChart_signed, ActualPreserver]

theorem rebase_chart_and_mixed_complex (o p : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (a d : OmegaHaarAnchorIndex)
    (r : R175Scalar) (x : ChartIndex → ℝ) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_reflection p (actualChartCut o b c ρ) (rebasedChartEmbed o p b c ρ x) =
      rebasedChartEmbed o p b c ρ (mark *ᵥ x) ∧
    omegaHaarCompletion_rebase o p (omegaHaarSpectralComplex o a d r U) =
      omegaHaarSpectralComplex p a d r (omegaHaarCompletion_rebase o p U) :=
  ⟨rebasedChart_reflection o p b c ρ x, r188Complex_rebase o p a d r U⟩

theorem pairing_map_injective (o p : OmegaNode TreeN.zero)
    (T : OmegaHaarNamedEnergyCompletion o → OmegaHaarNamedEnergyCompletion p)
    (hT : ∀ X Y, omegaHaarCompletion_pair p (T X) (T Y) = omegaHaarCompletion_pair o X Y) :
    Function.Injective T := by
  intro X Y h
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [← hT Z X, ← hT Z Y, h]

theorem pairing_map_zero (o p : OmegaNode TreeN.zero)
    (T : OmegaHaarNamedEnergyCompletion o → OmegaHaarNamedEnergyCompletion p)
    (hT : ∀ X Y, omegaHaarCompletion_pair p (T X) (T Y) = omegaHaarCompletion_pair o X Y) :
    T (omegaHaarCompletion_zero o) = omegaHaarCompletion_zero p := by
  apply (omegaHaarCompletion_pair_definite p _).mp
  rw [hT, omegaHaarCompletion_pair_zero_right]

theorem tip_no_pairing_preserving_intertwiner (o p : OmegaNode TreeN.zero)
    (c : TreeN) (hc : c ≠ TreeN.zero) (r s : R175Scalar) (hr : r ≠ 𝟘)
    (T : OmegaHaarNamedEnergyCompletion o → OmegaHaarNamedEnergyCompletion p)
    (hT : ∀ X Y, omegaHaarCompletion_pair p (T X) (T Y) = omegaHaarCompletion_pair o X Y) :
    ¬ (∀ U, T (omegaHaarSpectralComplex o (omegaHaarWitnessTernaryIndex o)
      (omegaHaarWitnessBinaryIndex o) r U) =
      omegaHaarSpectralComplex p (r188TipAnchor c (omegaHaarWitnessTernaryIndex o))
        (r188TipAnchor c (omegaHaarWitnessBinaryIndex o)) s (T U)) :=
  r188TipComplex_no_intertwiner o p c hc r s hr T
    (pairing_map_injective o p T hT) (pairing_map_zero o p T hT)

end
end CNNAComparison.MarkedStabilizer
