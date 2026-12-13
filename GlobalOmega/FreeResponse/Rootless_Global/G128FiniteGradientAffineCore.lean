import Rootless_Global.G119FiniteResponseLinearCore

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteGradient_constant
    (axis : TreeN) (a : QStar) :
    omegaFiniteGradient axis (fun _ => a) := by
  refine ⟨[], ?_⟩
  intro e _
  exact omegaEdgeDrop_const axis a e

theorem omegaPrimitiveFiniteResponse_constant
    (anchor : OmegaNode TreeN.zero) (a : QStar) :
    ∃ vs E, InL anchor vs ∧
      OmegaFiniteFreeResponse vs (fun _ => a) (fun _ => a) E := by
  exact (omegaFiniteGradient_iff_primitiveNonemptyResponse
    anchor (fun _ => a)).mp (omegaFiniteGradient_constant TreeN.zero a)

theorem omegaPrimitiveFiniteResponse_add
    (anchor : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → QStar)
    (hU : ∃ vs E, InL anchor vs ∧ OmegaFiniteFreeResponse vs U U E)
    (hV : ∃ ws M, InL anchor ws ∧ OmegaFiniteFreeResponse ws V V M) :
    ∃ zs G, InL anchor zs ∧
      OmegaFiniteFreeResponse zs
        (fun x => U x + V x) (fun x => U x + V x) G := by
  have h := omegaPrimitiveFiniteResponse_affineClosure
    anchor U V 𝟙 hU hV
  have heq : (fun x => U x + (𝟙 : QStar) * V x) =
      (fun x => U x + V x) := by
    funext x
    rw [one_mul]
  rw [heq] at h
  exact h

theorem omegaPrimitiveFiniteResponse_neg
    (anchor : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : ∃ vs E, InL anchor vs ∧ OmegaFiniteFreeResponse vs U U E) :
    ∃ vs E, InL anchor vs ∧
      OmegaFiniteFreeResponse vs (fun x => -U x) (fun x => -U x) E := by
  have hz := omegaPrimitiveFiniteResponse_constant anchor 𝟘
  have h := omegaPrimitiveFiniteResponse_affineClosure anchor
    (fun _ => 𝟘) U (-𝟙) hz hU
  have heq : (fun x => (𝟘 : QStar) + (-𝟙 : QStar) * U x) =
      (fun x => -U x) := by
    funext x
    rw [neg_mul, one_mul, zero_add]
  rw [heq] at h
  exact h

end Rootless
end LocalStar
