import Rootless_Global.G109OmegaFourSelectionSymmetry
import Rootless_Global.G112FiniteGradientFreeResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSwapInvariant_nonempty_all
    (P : TreeN → Prop)
    (hinv : ∀ a b c, P c ↔ P (RayAutomorphism.swap a b c))
    (a : TreeN) (ha : P a) : ∀ b, P b := by
  intro b
  have h := (hinv a b a).mp ha
  rw [RayAutomorphism.swap_left] at h
  exact h

theorem omegaFiniteNonemptySelection_not_allSwaps
    (S : List TreeN) (hne : ∃ a, InL a S) :
    ¬ (∀ a b c, InL c S ↔ InL (RayAutomorphism.swap a b c) S) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := OmegaTree.infinitely_many_children S
  intro hinv
  exact hb (omegaSwapInvariant_nonempty_all (fun x => InL x S) hinv a ha b)

theorem omegaFiniteOutFlux_active_not_allSwaps
    (axis : TreeN) (v : OmegaNode axis) (U : OmegaNode axis → QStar)
    (hfin : omegaFiniteOutFlux axis v U)
    (hactive : ∃ a, omegaOutFlux axis v U a ≠ 𝟘) :
    ¬ (∀ a b c, omegaOutFlux axis v U c ≠ 𝟘 ↔
      omegaOutFlux axis v U (RayAutomorphism.swap a b c) ≠ 𝟘) := by
  obtain ⟨S, hS⟩ := hfin
  obtain ⟨a, ha⟩ := hactive
  obtain ⟨b, hb⟩ := OmegaTree.infinitely_many_children S
  intro hinv
  have h := omegaSwapInvariant_nonempty_all
    (fun c => omegaOutFlux axis v U c ≠ 𝟘) hinv a ha b
  exact h (hS b hb)

theorem omegaFreeResponse_active_not_allSwaps
    (anchor v : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hactive : ∃ a, omegaOutFlux TreeN.zero v U a ≠ 𝟘) :
    ¬ (∀ a b c, omegaOutFlux TreeN.zero v U c ≠ 𝟘 ↔
      omegaOutFlux TreeN.zero v U (RayAutomorphism.swap a b c) ≠ 𝟘) := by
  have hfinite : omegaFiniteGradient TreeN.zero U :=
    omegaPrimitiveFreeResponse_finiteGradient_direct anchor vs g U E hU
  exact omegaFiniteOutFlux_active_not_allSwaps TreeN.zero v U
    (omegaFiniteGradient_local_flux TreeN.zero U hfinite v) hactive

end Rootless
end LocalStar
