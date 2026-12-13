import Rootless_Global.G166ConstructiveAnchorSection

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaAnchorNormalizeTrace_add
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaAnchorNormalizeTrace anchor vs (fun v => g v + h v) =
      (fun v => omegaAnchorNormalizeTrace anchor vs g v +
        omegaAnchorNormalizeTrace anchor vs h v) := by
  funext v
  cases hb : memB v vs with
  | false =>
      simp only [omegaAnchorNormalizeTrace, hb]
      rfl
  | true =>
      simp only [omegaAnchorNormalizeTrace, hb, neg_add]
      exact add_add_add_comm _ _ _ _

theorem omegaAnchorNormalizeTrace_scale
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (q : QStar) (g : OmegaNode TreeN.zero → QStar) :
    omegaAnchorNormalizeTrace anchor vs (fun v => q * g v) =
      (fun v => q * omegaAnchorNormalizeTrace anchor vs g v) := by
  funext v
  cases hb : memB v vs with
  | false =>
      simp only [omegaAnchorNormalizeTrace, hb]
      show (𝟘 : QStar) = q * 𝟘
      rw [mul_zero]
  | true =>
      simp only [omegaAnchorNormalizeTrace, hb]
      show q * g v + -(q * g anchor) = q * (g v + -g anchor)
      rw [left_distrib, mul_neg]

theorem omegaRelativeAnchorSection_add
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y : OmegaRelativeBoundary vs) :
    omegaRelativeAnchorSection anchor vs ha (omegaRelativeAdd vs x y) =
      (fun v => omegaRelativeAnchorSection anchor vs ha x v +
        omegaRelativeAnchorSection anchor vs ha y v) := by
  induction x using Quot.ind with
  | _ g =>
    induction y using Quot.ind with
    | _ h =>
      change omegaAnchorNormalizeTrace anchor vs (fun v => g v + h v) =
        (fun v => omegaAnchorNormalizeTrace anchor vs g v +
          omegaAnchorNormalizeTrace anchor vs h v)
      exact omegaAnchorNormalizeTrace_add anchor vs g h

theorem omegaRelativeAnchorSection_scale
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (q : QStar) (x : OmegaRelativeBoundary vs) :
    omegaRelativeAnchorSection anchor vs ha (omegaRelativeScale vs q x) =
      (fun v => q * omegaRelativeAnchorSection anchor vs ha x v) := by
  induction x using Quot.ind with
  | _ g =>
      change omegaAnchorNormalizeTrace anchor vs (fun v => q * g v) =
        (fun v => q * omegaAnchorNormalizeTrace anchor vs g v)
      exact omegaAnchorNormalizeTrace_scale anchor vs q g

theorem omegaRelativeAnchorSection_injective
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y : OmegaRelativeBoundary vs)
    (h : omegaRelativeAnchorSection anchor vs ha x =
         omegaRelativeAnchorSection anchor vs ha y) : x = y := by
  have he := congrArg (omegaRelativeBoundaryClass vs) h
  rw [omegaRelativeAnchorSection_right_inverse,
      omegaRelativeAnchorSection_right_inverse] at he
  exact he

theorem omegaRelativeBoundary_eq_iff_anchor_coordinates
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y : OmegaRelativeBoundary vs) :
    x = y ↔ omegaRelativeAnchorSection anchor vs ha x =
      omegaRelativeAnchorSection anchor vs ha y := by
  constructor
  · intro h
    rw [h]
  · exact omegaRelativeAnchorSection_injective anchor vs ha x y

theorem omegaRelativeAnchorSection_restriction
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (hsub : ∀ v, InL v vs → InL v ws)
    (x : OmegaRelativeBoundary ws) :
    omegaRelativeAnchorSection anchor vs ha
      (omegaRelativeRestriction vs ws hsub x) =
    omegaAnchorNormalizeTrace anchor vs
      (omegaRelativeAnchorSection anchor ws (hsub anchor ha) x) := by
  induction x using Quot.ind with
  | _ g =>
      change omegaAnchorNormalizeTrace anchor vs g =
        omegaAnchorNormalizeTrace anchor vs
          (omegaAnchorNormalizeTrace anchor ws g)
      funext v
      cases hb : memB v vs with
      | false =>
          simp only [omegaAnchorNormalizeTrace, hb]
          rfl
      | true =>
          have hv : InL v vs := (memB_iff v vs).mp hb
          have hwv : InL v ws := hsub v hv
          have hwa : InL anchor ws := hsub anchor ha
          simp only [omegaAnchorNormalizeTrace, hb, memB_true hwv,
            memB_true hwa]
          show g v + -g anchor = (g v + -g anchor) + -(g anchor + -g anchor)
          rw [add_neg_cancel, neg_zero, add_zero]

end Rootless
end LocalStar
