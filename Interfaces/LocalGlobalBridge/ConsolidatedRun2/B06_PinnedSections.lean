import Rootless_Global.G749PinnedGradientGaugeEquivalence

namespace LocalStar.Rootless

/-- A family of pinned potentials is compatible with every change of pin exactly
when it integrates one uniquely determined square-bounded edge field at every pin. -/
theorem run2B06_pinnedSections_iff_uniqueGradient (a₀ : OmegaNode TreeN.zero)
    (s : (a : OmegaNode TreeN.zero) → OmegaPinnedRealEnergyCarrier a) :
    (∀ a b : OmegaNode TreeN.zero, omegaPinnedRealRebase (s a) b = s b) ↔
      ∃ g : r29SquareGradient,
        (∀ a : OmegaNode TreeN.zero, r29IntegralOf a g = s a) ∧
        ∀ h : r29SquareGradient,
          (∀ a : OmegaNode TreeN.zero, r29IntegralOf a h = s a) → h = g := by
  constructor
  · intro hs
    refine ⟨r29GradientOf a₀ (s a₀), ?_, ?_⟩
    · intro a
      calc
        r29IntegralOf a (r29GradientOf a₀ (s a₀)) =
            omegaPinnedRealRebase (r29IntegralOf a₀ (r29GradientOf a₀ (s a₀))) a :=
          (r29IntegralOf_rebase a₀ a _).symm
        _ = omegaPinnedRealRebase (s a₀) a :=
          congrArg (fun U : OmegaPinnedRealEnergyCarrier a₀ => omegaPinnedRealRebase U a)
            (r29IntegralOf_gradient a₀ (s a₀))
        _ = s a := hs a₀ a
    · intro h hh
      calc
        h = r29GradientOf a₀ (r29IntegralOf a₀ h) := (r29GradientOf_integral a₀ h).symm
        _ = r29GradientOf a₀ (s a₀) := congrArg (r29GradientOf a₀) (hh a₀)
  · intro h
    obtain ⟨g, hg, _⟩ := h
    intro a b
    calc
      omegaPinnedRealRebase (s a) b = omegaPinnedRealRebase (r29IntegralOf a g) b :=
        congrArg (fun U : OmegaPinnedRealEnergyCarrier a => omegaPinnedRealRebase U b) (hg a).symm
      _ = r29IntegralOf b g := r29IntegralOf_rebase a b g
      _ = s b := hg b

end LocalStar.Rootless

#print axioms LocalStar.Rootless.run2B06_pinnedSections_iff_uniqueGradient
