import Rootless_Global.G45ComputedConfluentGeodesic
import Rootless_Global.G43PrimitiveTwoTerminalGlobalExistence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Executable rational-valued potential: the two-terminal global solution
    with its confluent path computed directly from Ω vertex data. -/
def omegaComputedPairPotential (u v : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar :=
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  if u = v then (fun _ => g u)
  else omegaConfluentSeriesPotential u v (omegaComputedConfluentPath u v)
    (g u) (g v)

/-- Executable rational energy of the primitive two-terminal free response. -/
def omegaComputedPairEnergy (u v : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) : QStar :=
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  if u = v then 𝟘
  else omegaConfluentSeriesEnergy (omegaComputedConfluentPath u v)
    (g u) (g v)

/-- The explicitly computed pair satisfies the original full-Ω variational
    specification. In particular, the zero-distance case has just one
    prescribed terminal value, not two conflicting constraints. -/
theorem omegaComputedPair_isFreeResponse
    (u v : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse [u, v] g
      (omegaComputedPairPotential u v g)
      (omegaComputedPairEnergy u v g) := by
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  by_cases h : u = v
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
    change OmegaFiniteFreeResponse [u, u] g
      (if u = u then (fun _ => g u)
        else omegaConfluentSeriesPotential u u (omegaComputedConfluentPath u u)
          (g u) (g u))
      (if u = u then 𝟘
        else omegaConfluentSeriesEnergy (omegaComputedConfluentPath u u)
          (g u) (g u))
    rw [ite_eq_left (Eq.refl u), ite_eq_left (Eq.refl u)]
    exact omegaPrimitiveFreeResponse_const [u, u] g (g u) hg
  · change OmegaFiniteFreeResponse [u, v] g
      (if u = v then (fun _ => g u)
        else omegaConfluentSeriesPotential u v (omegaComputedConfluentPath u v)
          (g u) (g v))
      (if u = v then 𝟘
        else omegaConfluentSeriesEnergy (omegaComputedConfluentPath u v)
          (g u) (g v))
    rw [ite_eq_right h, ite_eq_right h]
    exact omegaFiniteFreeResponse_confluentPair u v
      (omegaComputedConfluentPath u v) h g

/-- Independent uniqueness of the computed field and its energy; this uses
    only the earlier primitive pair rigidity and the directly computed path. -/
theorem omegaComputedPair_unique
    (u v : OmegaNode TreeN.zero)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (h : OmegaFiniteFreeResponse [u, v] g U E) :
    U = omegaComputedPairPotential u v g ∧
      E = omegaComputedPairEnergy u v g := by
  obtain ⟨W, M, _, hunique⟩ := omegaPrimitivePair_freeResponse_exists_unique u v g
  have hW := hunique U E h
  have hComputed := hunique (omegaComputedPairPotential u v g)
    (omegaComputedPairEnergy u v g) (omegaComputedPair_isFreeResponse u v g)
  exact ⟨hW.1.trans hComputed.1.symm,
    hW.2.trans hComputed.2.symm⟩

end Rootless
end LocalStar
