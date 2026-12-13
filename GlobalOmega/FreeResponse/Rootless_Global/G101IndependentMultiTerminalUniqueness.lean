import Rootless_Global.G100IndependentMultiTerminalExistence
import Rootless_Global.G76AffineResponse
import Rootless_Global.G47FiniteTerminalPairwiseBounds

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Two primitive global minimizers with identical finite, nonempty boundary
    data coincide pointwise.  This does not use a chart uniqueness theorem. -/
theorem omegaFiniteFreeResponse_unique_potential_independent
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (g U V : OmegaNode TreeN.zero → QStar)
    (E M : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs g V M) : U = V := by
  have hd := omegaFiniteFreeResponse_affine_computedHull
    anchor vs g g U V E M (-𝟙) hU hV
  have hg0 : ∀ x, InL x vs →
      (fun y => g y + (-𝟙 : QStar) * g y) x = 𝟘 := by
    intro x _
    change g x + (-𝟙 : QStar) * g x = 𝟘
    rw [neg_mul, one_mul, add_neg_cancel]
  have hconstant := (omegaPrimitiveFreeResponse_const_unique
    vs ⟨anchor, ha⟩
    (fun x => g x + (-𝟙 : QStar) * g x)
    (fun x => U x + (-𝟙 : QStar) * V x)
    𝟘 _ hg0 hd).1
  funext x
  have hx := congrFun hconstant x
  change U x + (-𝟙 : QStar) * V x = 𝟘 at hx
  rw [neg_mul, one_mul] at hx
  have heq := congrArg (fun q : QStar => q + V x) hx
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at heq
  exact heq

/-- Both the potential and its least rational energy bound are unique. -/
theorem omegaFiniteFreeResponse_unique_independent
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (g U V : OmegaNode TreeN.zero → QStar)
    (E M : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs g V M) : U = V ∧ E = M := by
  constructor
  · exact omegaFiniteFreeResponse_unique_potential_independent
      anchor vs ha g U V E M hU hV
  · exact omegaFreeResponse_energy_unique_primitive vs g U V E M hU hV

/-- Existence and uniqueness of a primitive global finite-terminal response,
    including its least energy bound, without chart-based existence. -/
theorem omegaFiniteFreeResponse_exists_unique_independent
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (g : OmegaNode TreeN.zero → QStar) :
    ∃ U, ∃ E, OmegaFiniteFreeResponse vs g U E ∧
      ∀ V M, OmegaFiniteFreeResponse vs g V M → V = U ∧ M = E := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha g
  refine ⟨U, E, hU, ?_⟩
  intro V M hV
  exact omegaFiniteFreeResponse_unique_independent
    anchor vs ha g V U M E hV hU

/-- Existence also holds with no prescribed terminal, where uniqueness of the
    potential is not claimed. -/
theorem omegaFiniteFreeResponse_exists_all_finite_independent
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U, ∃ E, OmegaFiniteFreeResponse vs g U E := by
  cases vs with
  | nil =>
      have hg : ∀ v, InL v ([] : List (OmegaNode TreeN.zero)) →
          g v = 𝟘 := by
        intro v hv
        exact False.elim hv
      exact omegaPrimitiveFreeResponse_const_exists [] g 𝟘 hg
  | cons v vs =>
      exact omegaFiniteFreeResponse_exists_independent v (v :: vs)
        (Or.inl rfl) g

/-- With no prescribed terminal, the global minimum is attained by
    different constant potentials, so unconditional potential uniqueness
    would be false.  A vertex is supplied as a concrete inequality witness. -/
theorem omegaFiniteFreeResponse_empty_potential_nonunique
    (w : OmegaNode TreeN.zero) (g : OmegaNode TreeN.zero → QStar) :
    ∃ U V : OmegaNode TreeN.zero → QStar,
      OmegaFiniteFreeResponse [] g U 𝟘 ∧
      OmegaFiniteFreeResponse [] g V 𝟘 ∧ U ≠ V := by
  have hg0 : ∀ v, InL v ([] : List (OmegaNode TreeN.zero)) →
      g v = 𝟘 := by
    intro v hv
    exact False.elim hv
  have hg1 : ∀ v, InL v ([] : List (OmegaNode TreeN.zero)) →
      g v = 𝟙 := by
    intro v hv
    exact False.elim hv
  refine ⟨fun _ => 𝟘, fun _ => 𝟙,
    omegaPrimitiveFreeResponse_const [] g 𝟘 hg0,
    omegaPrimitiveFreeResponse_const [] g 𝟙 hg1, ?_⟩
  intro h
  have heq := congrFun h w
  change (𝟘 : QStar) = 𝟙 at heq
  exact TField.zero_ne_one heq

end Rootless
end LocalStar
