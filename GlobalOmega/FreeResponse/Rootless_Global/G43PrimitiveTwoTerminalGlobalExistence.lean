import Rootless_Global.G42ConfluentResponseCanonicity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A chart-free existence-and-uniqueness result for EVERY pair of primitive
    Ω-vertices, including equal terminals. The equal-terminal case has the
    constant minimizer with energy zero; unequal terminals use the finite
    confluent certificate obtained solely from primitive backward chains.
    Only the primitive graph and common Foundation are required. -/
theorem omegaPrimitivePair_freeResponse_exists_unique
    (u v : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar, ∃ E : QStar,
      OmegaFiniteFreeResponse [u, v] g U E ∧
      ∀ V M, OmegaFiniteFreeResponse [u, v] g V M →
        V = U ∧ M = E := by
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  by_cases huv : u = v
  · subst v
    have hg : ∀ w, InL w [u, u] → g w = g u := by
      intro w hw
      change w = u ∨ w = u ∨ False at hw
      cases hw with
      | inl he => rw [he]
      | inr he =>
          cases he with
          | inl he => rw [he]
          | inr he => exact he.elim
    have hC := omegaPrimitiveFreeResponse_const [u, u] g (g u) hg
    have hn : ∃ w, InL w [u, u] := ⟨u, Or.inl rfl⟩
    refine ⟨fun _ => g u, 𝟘, hC, ?_⟩
    intro V M hV
    exact omegaPrimitiveFreeResponse_const_unique [u, u] hn g V (g u) M hg hV
  · obtain ⟨p, _⟩ := omegaConfluentPath_exists u v
    exact omegaConfluentPair_exists_unique u v p huv g

end Rootless
end LocalStar
