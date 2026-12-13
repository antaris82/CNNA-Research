import Rootless_Global.G107AbstractResponseDualAlgebra
import Rootless_Global.G175AnchorFreeDtNAndDualEmbedding

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaRelativeResponseFunctional
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x : OmegaRelativeBoundary vs) : OmegaRelativeBoundary vs → QStar :=
  omegaRelativeDtNValue anchor vs ha x

theorem omegaRelativeResponseFunctional_injective
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y : OmegaRelativeBoundary vs)
    (h : omegaRelativeResponseFunctional anchor vs ha x =
      omegaRelativeResponseFunctional anchor vs ha y) : x = y := by
  apply omegaRelativeDtNValue_separates anchor vs ha x y
  intro z
  exact congrFun h z

theorem omegaRelativeResponseFunctional_linear_test
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y z : OmegaRelativeBoundary vs) (a : QStar) :
    omegaRelativeResponseFunctional anchor vs ha x
        (omegaRelativeAdd vs y (omegaRelativeScale vs a z)) =
      omegaRelativeResponseFunctional anchor vs ha x y +
        a * omegaRelativeResponseFunctional anchor vs ha x z :=
  omegaRelativeDtNValue_linear_test anchor vs ha x y z a

theorem omegaRelativeResponseFunctional_anchor_independent
    (a b : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs) (hb : InL b vs)
    (x : OmegaRelativeBoundary vs) :
    omegaRelativeResponseFunctional a vs ha x =
      omegaRelativeResponseFunctional b vs hb x := by
  funext y
  exact omegaRelativeDtNValue_anchor_independent a b vs ha hb x y

theorem omegaRelativeResponseFunctional_zero
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (z : OmegaRelativeBoundary vs) :
    omegaRelativeResponseFunctional anchor vs ha (omegaRelativeZero vs) z = 𝟘 := by
  induction z using Quot.ind with
  | _ h =>
    change omegaIndependentBoundaryCurrentValue anchor vs ha (fun _ => 𝟘) h = 𝟘
    exact omegaIndependentBoundaryCurrentValue_unique anchor vs ha (fun _ => 𝟘) h 𝟘
      (omegaIndependentFlux_constant_source_zero anchor vs ha (fun _ => 𝟘) h 𝟘
        (fun _ _ => rfl))

theorem omegaRelativeNeg_eq_scale_neg_one
    (vs : List (OmegaNode TreeN.zero)) (x : OmegaRelativeBoundary vs) :
    omegaRelativeNeg vs x = omegaRelativeScale vs (-𝟙) x := by
  induction x using Quot.ind with
  | _ g =>
    change omegaRelativeBoundaryClass vs (fun v => -g v) =
      omegaRelativeBoundaryClass vs (fun v => (-𝟙) * g v)
    apply congrArg (omegaRelativeBoundaryClass vs)
    funext v
    rw [neg_mul, one_mul]

theorem omegaRelativeResponseFunctional_neg
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x z : OmegaRelativeBoundary vs) :
    omegaRelativeResponseFunctional anchor vs ha (omegaRelativeNeg vs x) z =
      -omegaRelativeResponseFunctional anchor vs ha x z := by
  have h := omegaRelativeDtNValue_linear_source anchor vs ha
    (omegaRelativeZero vs) x z (-𝟙)
  have hleft : omegaRelativeAdd vs (omegaRelativeZero vs)
      (omegaRelativeScale vs (-𝟙) x) = omegaRelativeNeg vs x := by
    rw [omegaRelativeAdd_comm, omegaRelativeAdd_zero, ← omegaRelativeNeg_eq_scale_neg_one]
  rw [hleft] at h
  change omegaRelativeResponseFunctional anchor vs ha (omegaRelativeNeg vs x) z =
    omegaRelativeResponseFunctional anchor vs ha (omegaRelativeZero vs) z +
      (-𝟙) * omegaRelativeResponseFunctional anchor vs ha x z at h
  rw [omegaRelativeResponseFunctional_zero, zero_add, neg_mul, one_mul] at h
  exact h

theorem omegaRelativeNeg_involutive
    (vs : List (OmegaNode TreeN.zero)) (x : OmegaRelativeBoundary vs) :
    omegaRelativeNeg vs (omegaRelativeNeg vs x) = x := by
  induction x using Quot.ind with
  | _ g =>
    change omegaRelativeBoundaryClass vs (fun v => -(-g v)) =
      omegaRelativeBoundaryClass vs g
    apply congrArg (omegaRelativeBoundaryClass vs)
    funext v
    exact neg_neg _

structure OmegaRepresentedResponseDual (vs : List (OmegaNode TreeN.zero)) where
  source : OmegaRelativeBoundary vs

def omegaRepresentedResponseDual_functional
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (d : OmegaRepresentedResponseDual vs) : OmegaRelativeBoundary vs → QStar :=
  omegaRelativeResponseFunctional anchor vs ha d.source

theorem omegaRepresentedResponseDual_functional_injective
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (d e : OmegaRepresentedResponseDual vs)
    (h : omegaRepresentedResponseDual_functional anchor vs ha d =
      omegaRepresentedResponseDual_functional anchor vs ha e) : d = e := by
  cases d with
  | mk x =>
    cases e with
    | mk y =>
      have hxy : x = y := omegaRelativeResponseFunctional_injective anchor vs ha x y h
      rw [hxy]

def omegaRepresentedResponseSignedIso
    (vs : List (OmegaNode TreeN.zero)) :
    SignedResponseIso (OmegaRelativeBoundary vs) (OmegaRepresentedResponseDual vs) where
  negV := omegaRelativeNeg vs
  negD := fun d => ⟨omegaRelativeNeg vs d.source⟩
  negV_involutive := omegaRelativeNeg_involutive vs
  toDual := fun x => ⟨x⟩
  fromDual := fun d => d.source
  from_to := fun _ => rfl
  to_from := by
    intro d
    cases d
    rfl
  to_neg := fun _ => rfl

theorem omegaRepresentedResponse_split_fixed_iff
    (vs : List (OmegaNode TreeN.zero))
    (x : OmegaRelativeBoundary vs) (d : OmegaRepresentedResponseDual vs) :
    (omegaRepresentedResponseSignedIso vs).split (x, d) = (x, d) ↔
      d.source = x := by
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    cases d with
    | mk y =>
      change y = x at h
      rw [h]
      rfl

theorem omegaRepresentedResponse_neg_functional
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (d : OmegaRepresentedResponseDual vs) (z : OmegaRelativeBoundary vs) :
    omegaRepresentedResponseDual_functional anchor vs ha
      ((omegaRepresentedResponseSignedIso vs).negD d) z =
    -omegaRepresentedResponseDual_functional anchor vs ha d z :=
  omegaRelativeResponseFunctional_neg anchor vs ha d.source z

theorem omegaRepresentedResponse_split_fixed_iff_current
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x : OmegaRelativeBoundary vs) (d : OmegaRepresentedResponseDual vs) :
    (omegaRepresentedResponseSignedIso vs).split (x, d) = (x, d) ↔
      omegaRepresentedResponseDual_functional anchor vs ha d =
        omegaRelativeResponseFunctional anchor vs ha x := by
  constructor
  · intro h
    have hx := (omegaRepresentedResponse_split_fixed_iff vs x d).mp h
    change omegaRelativeResponseFunctional anchor vs ha d.source =
      omegaRelativeResponseFunctional anchor vs ha x
    rw [hx]
  · intro h
    apply (omegaRepresentedResponse_split_fixed_iff vs x d).mpr
    apply omegaRelativeResponseFunctional_injective anchor vs ha d.source x
    exact h

end Rootless
end LocalStar
