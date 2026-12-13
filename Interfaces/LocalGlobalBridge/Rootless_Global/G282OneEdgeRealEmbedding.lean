import Rootless_Global.G281CertifiedCutEnergyIsometry
import Rootless_Global.G0j41PinnedRealEnergyScaling

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! # G282 — One primitive edge inside the real energy carrier

A single primitive Omega edge `(v, c)` carries a rational unit potential.
Scaling it by an arbitrary real number `α` stays inside the existing pinned
real energy carrier.  If `α` is not the image of a rational number, the
result is not the pinned image of any rational potential.

The module is generic in `α`.  It constructs no irrational number. -/

/-- Rational unit potential of one primitive edge: `0` at `v`, `1` at the
    child `c`, constant across every other edge. -/
def omegaOneEdgeUnit (v : OmegaNode TreeN.zero) (c : TreeN) :
    OmegaNode TreeN.zero → QStar :=
  omegaSiblingFinitePotential v [c] (fun _ => 𝟙) 𝟘

theorem omegaOneEdgeUnit_nodup (c : TreeN) : NodupL [c] :=
  ⟨fun h => h, trivial⟩

theorem omegaOneEdgeUnit_parent (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaOneEdgeUnit v c v = 𝟘 :=
  omegaSiblingFinitePotential_parent v [c] (fun _ => 𝟙) 𝟘

theorem omegaOneEdgeUnit_child (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaOneEdgeUnit v c (omegaStep TreeN.zero v c) = 𝟙 :=
  omegaSiblingFinitePotential_leaf v [c] (omegaOneEdgeUnit_nodup c)
    (fun _ => 𝟙) 𝟘 c (Or.inl rfl)

theorem omegaOneEdgeUnit_bounded (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaBoundedEnergy TreeN.zero (omegaOneEdgeUnit v c) :=
  ⟨_, omegaSiblingFinitePotential_energyBound v [c]
    (omegaOneEdgeUnit_nodup c) (fun _ => 𝟙) 𝟘⟩

/-- The real one-edge element with coefficient `α`, pinned at `v`. -/
def omegaOneEdgeReal (v : OmegaNode TreeN.zero) (c : TreeN)
    (α : TreeR QStar) : OmegaPinnedRealEnergyCarrier v :=
  omegaPinnedRealScale α
    (omegaPinnedRationalPotential v (omegaOneEdgeUnit v c)
      (omegaOneEdgeUnit_bounded v c))

/-- Its value at the child is exactly `α`. -/
theorem omegaOneEdgeReal_child (v : OmegaNode TreeN.zero) (c : TreeN)
    (α : TreeR QStar) :
    (omegaOneEdgeReal v c α).potential (omegaStep TreeN.zero v c) = α := by
  change α * (TreeR.ofQ (omegaOneEdgeUnit v c (omegaStep TreeN.zero v c)) +
    -TreeR.ofQ (omegaOneEdgeUnit v c v)) = α
  rw [omegaOneEdgeUnit_child, omegaOneEdgeUnit_parent, TreeR.ofQ_zero,
    TreeR.ofQ_one, neg_zero, add_zero, mul_one]

/-- Its primitive drop on the edge `(v, c)` is exactly `-α`. -/
theorem omegaOneEdgeReal_drop (v : OmegaNode TreeN.zero) (c : TreeN)
    (α : TreeR QStar) :
    omegaRealEdgeDrop (omegaOneEdgeReal v c α).potential (v, c) = -α := by
  change (omegaOneEdgeReal v c α).potential v +
    -(omegaOneEdgeReal v c α).potential (omegaStep TreeN.zero v c) = -α
  rw [(omegaOneEdgeReal v c α).gauge, omegaOneEdgeReal_child, zero_add]

/-- The coefficient is recovered from the element: the one-edge embedding
    is injective. -/
theorem omegaOneEdgeReal_injective (v : OmegaNode TreeN.zero) (c : TreeN)
    (α β : TreeR QStar)
    (h : omegaOneEdgeReal v c α = omegaOneEdgeReal v c β) : α = β := by
  have hc := congrArg
    (fun A : OmegaPinnedRealEnergyCarrier v =>
      A.potential (omegaStep TreeN.zero v c)) h
  change (omegaOneEdgeReal v c α).potential (omegaStep TreeN.zero v c) =
    (omegaOneEdgeReal v c β).potential (omegaStep TreeN.zero v c) at hc
  rw [omegaOneEdgeReal_child, omegaOneEdgeReal_child] at hc
  exact hc

/-- **Strict extension, conditional on an irrational scalar.**  If `α` is
    not the image of any rational number, the one-edge element is not the
    pinned image of any rational potential of bounded energy. -/
theorem omegaOneEdgeReal_not_rational (v : OmegaNode TreeN.zero) (c : TreeN)
    (α : TreeR QStar) (hα : ∀ q : QStar, α ≠ TreeR.ofQ q)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) :
    omegaPinnedRationalPotential v U hU ≠ omegaOneEdgeReal v c α := by
  intro h
  have hc := congrArg
    (fun A : OmegaPinnedRealEnergyCarrier v =>
      A.potential (omegaStep TreeN.zero v c)) h
  change TreeR.ofQ (U (omegaStep TreeN.zero v c)) + -TreeR.ofQ (U v) =
    (omegaOneEdgeReal v c α).potential (omegaStep TreeN.zero v c) at hc
  rw [omegaOneEdgeReal_child, ← TreeR.ofQ_neg, ← TreeR.ofQ_add] at hc
  exact hα _ hc.symm

/-- Conversely a rational coefficient gives a rational value at the child:
    the obstruction above is exactly irrationality of the coefficient. -/
theorem omegaOneEdgeReal_rational_child (v : OmegaNode TreeN.zero) (c : TreeN)
    (q : QStar) :
    (omegaOneEdgeReal v c (TreeR.ofQ q)).potential
      (omegaStep TreeN.zero v c) = TreeR.ofQ q :=
  omegaOneEdgeReal_child v c (TreeR.ofQ q)

end Rootless
end LocalStar
