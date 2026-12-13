import Rootless_Global.G144OmegaQuotientFluxRelation

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Zero relative trace. This is a genuine quotient class, not a
particular grounded terminal. -/
def omegaRelativeZero (vs : List (OmegaNode TreeN.zero)) :
    OmegaRelativeBoundary vs :=
  omegaRelativeBoundaryClass vs (fun _ => 𝟘)

/-- Addition of representatives respects both terminal-gauge relations.
This lemma avoids using the mathlib-only two-quotient lift API. -/
theorem omegaRelativeAdd_gauge
    (vs : List (OmegaNode TreeN.zero))
    (g g' h h' : OmegaNode TreeN.zero → QStar)
    (hg : OmegaTraceGaugeEq vs g g')
    (hh : OmegaTraceGaugeEq vs h h') :
    OmegaTraceGaugeEq vs (fun v => g v + h v)
      (fun v => g' v + h' v) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  refine ⟨a + b, ?_⟩
  intro v hv
  change g v + h v = (g' v + h' v) + (a + b)
  rw [ha v hv, hb v hv]
  exact add_add_add_comm _ _ _ _

/-- Addition of relative terminal classes. Its nested core `Quot.lift`
construction is choice-free and does not depend on mathlib or Setoid. -/
def omegaRelativeAdd (vs : List (OmegaNode TreeN.zero))
    (x y : OmegaRelativeBoundary vs) : OmegaRelativeBoundary vs :=
  (Quot.lift
    (fun g => Quot.lift
      (fun h => omegaRelativeBoundaryClass vs (fun v => g v + h v))
      (by
        intro h h' hh
        apply omegaRelativeBoundary_gauge_sound
        exact omegaRelativeAdd_gauge vs g g h h'
          (omegaTraceGaugeEq_refl vs g) hh))
    (by
      intro g g' hg
      funext y'
      induction y' using Quot.ind
      apply omegaRelativeBoundary_gauge_sound
      exact omegaRelativeAdd_gauge vs g g' _ _ hg
        (omegaTraceGaugeEq_refl vs _)) x) y

/-- Negation of a relative terminal class. -/
def omegaRelativeNeg (vs : List (OmegaNode TreeN.zero))
    (x : OmegaRelativeBoundary vs) : OmegaRelativeBoundary vs :=
  Quot.liftOn x
    (fun g => omegaRelativeBoundaryClass vs (fun v => -g v))
    (by
      intro g h hg
      apply omegaRelativeBoundary_gauge_sound
      obtain ⟨a, ha⟩ := hg
      refine ⟨-a, ?_⟩
      intro v hv
      change -g v = -h v + -a
      rw [ha v hv, neg_add])

/-- Scalar multiplication from the existing project-intrinsic QStar field. -/
def omegaRelativeScale (vs : List (OmegaNode TreeN.zero))
    (q : QStar) (x : OmegaRelativeBoundary vs) : OmegaRelativeBoundary vs :=
  Quot.liftOn x
    (fun g => omegaRelativeBoundaryClass vs (fun v => q * g v))
    (by
      intro g h hg
      apply omegaRelativeBoundary_gauge_sound
      obtain ⟨a, ha⟩ := hg
      refine ⟨q * a, ?_⟩
      intro v hv
      change q * g v = q * h v + q * a
      rw [ha v hv, left_distrib])

/-- Computing the sum on genuine quotient representatives. -/
theorem omegaRelativeAdd_class (vs : List (OmegaNode TreeN.zero))
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaRelativeAdd vs (omegaRelativeBoundaryClass vs g)
      (omegaRelativeBoundaryClass vs h) =
    omegaRelativeBoundaryClass vs (fun v => g v + h v) := rfl

theorem omegaRelativeNeg_class (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) :
    omegaRelativeNeg vs (omegaRelativeBoundaryClass vs g) =
    omegaRelativeBoundaryClass vs (fun v => -g v) := rfl

theorem omegaRelativeScale_class (vs : List (OmegaNode TreeN.zero))
    (q : QStar) (g : OmegaNode TreeN.zero → QStar) :
    omegaRelativeScale vs q (omegaRelativeBoundaryClass vs g) =
    omegaRelativeBoundaryClass vs (fun v => q * g v) := rfl

/-- The relative terminal carrier has a proven additive identity. -/
theorem omegaRelativeAdd_zero (vs : List (OmegaNode TreeN.zero))
    (x : OmegaRelativeBoundary vs) :
    omegaRelativeAdd vs x (omegaRelativeZero vs) = x := by
  induction x using Quot.ind with
  | _ g =>
    change omegaRelativeAdd vs (omegaRelativeBoundaryClass vs g) (omegaRelativeZero vs) = omegaRelativeBoundaryClass vs g
    unfold omegaRelativeZero
    rw [omegaRelativeAdd_class]
    apply congrArg (omegaRelativeBoundaryClass vs)
    funext v
    exact add_zero _

/-- Additive commutativity follows from the project-intrinsic field. -/
theorem omegaRelativeAdd_comm (vs : List (OmegaNode TreeN.zero))
    (x y : OmegaRelativeBoundary vs) :
    omegaRelativeAdd vs x y = omegaRelativeAdd vs y x := by
  induction x using Quot.ind with
  | _ g =>
    induction y using Quot.ind with
    | _ h =>
      change omegaRelativeAdd vs (omegaRelativeBoundaryClass vs g) (omegaRelativeBoundaryClass vs h) = omegaRelativeAdd vs (omegaRelativeBoundaryClass vs h) (omegaRelativeBoundaryClass vs g)
      simp only [omegaRelativeAdd_class]
      apply congrArg (omegaRelativeBoundaryClass vs)
      funext v
      exact add_comm _ _

/-- Associativity of relative addition, proved on quotients. -/
theorem omegaRelativeAdd_assoc (vs : List (OmegaNode TreeN.zero))
    (x y z : OmegaRelativeBoundary vs) :
    omegaRelativeAdd vs (omegaRelativeAdd vs x y) z =
      omegaRelativeAdd vs x (omegaRelativeAdd vs y z) := by
  induction x using Quot.ind with
  | _ g =>
    induction y using Quot.ind with
    | _ h =>
      induction z using Quot.ind with
      | _ k =>
        change omegaRelativeAdd vs (omegaRelativeAdd vs (omegaRelativeBoundaryClass vs g) (omegaRelativeBoundaryClass vs h)) (omegaRelativeBoundaryClass vs k) = omegaRelativeAdd vs (omegaRelativeBoundaryClass vs g) (omegaRelativeAdd vs (omegaRelativeBoundaryClass vs h) (omegaRelativeBoundaryClass vs k))
        simp only [omegaRelativeAdd_class]
        apply congrArg (omegaRelativeBoundaryClass vs)
        funext v
        exact add_assoc _ _ _

/-- Negation cancels after quotienting by terminal constants. -/
theorem omegaRelativeAdd_neg (vs : List (OmegaNode TreeN.zero))
    (x : OmegaRelativeBoundary vs) :
    omegaRelativeAdd vs x (omegaRelativeNeg vs x) = omegaRelativeZero vs := by
  induction x using Quot.ind with
  | _ g =>
    change omegaRelativeAdd vs (omegaRelativeBoundaryClass vs g) (omegaRelativeNeg vs (omegaRelativeBoundaryClass vs g)) = omegaRelativeZero vs
    unfold omegaRelativeZero
    simp only [omegaRelativeNeg_class, omegaRelativeAdd_class]
    apply congrArg (omegaRelativeBoundaryClass vs)
    funext v
    exact add_neg_cancel _

/-- Unit QStar scaling is the identity. -/
theorem omegaRelativeScale_one (vs : List (OmegaNode TreeN.zero))
    (x : OmegaRelativeBoundary vs) :
    omegaRelativeScale vs 𝟙 x = x := by
  induction x using Quot.ind with
  | _ g =>
    change omegaRelativeScale vs 𝟙 (omegaRelativeBoundaryClass vs g) = omegaRelativeBoundaryClass vs g
    rw [omegaRelativeScale_class]
    apply congrArg (omegaRelativeBoundaryClass vs)
    funext v
    exact one_mul _

/-- The scalar action respects two successive QStar multiplications. -/
theorem omegaRelativeScale_mul (vs : List (OmegaNode TreeN.zero))
    (a b : QStar) (x : OmegaRelativeBoundary vs) :
    omegaRelativeScale vs a (omegaRelativeScale vs b x) =
      omegaRelativeScale vs (a * b) x := by
  induction x using Quot.ind with
  | _ g =>
    change omegaRelativeScale vs a (omegaRelativeScale vs b (omegaRelativeBoundaryClass vs g)) = omegaRelativeScale vs (a*b) (omegaRelativeBoundaryClass vs g)
    simp only [omegaRelativeScale_class]
    apply congrArg (omegaRelativeBoundaryClass vs)
    funext v
    exact (mul_assoc _ _ _).symm

/-- Left distributivity of the action on the quotient. -/
theorem omegaRelativeScale_add (vs : List (OmegaNode TreeN.zero))
    (q : QStar) (x y : OmegaRelativeBoundary vs) :
    omegaRelativeScale vs q (omegaRelativeAdd vs x y) =
      omegaRelativeAdd vs (omegaRelativeScale vs q x)
        (omegaRelativeScale vs q y) := by
  induction x using Quot.ind with
  | _ g =>
    induction y using Quot.ind with
    | _ h =>
      change omegaRelativeScale vs q (omegaRelativeAdd vs (omegaRelativeBoundaryClass vs g) (omegaRelativeBoundaryClass vs h)) = omegaRelativeAdd vs (omegaRelativeScale vs q (omegaRelativeBoundaryClass vs g)) (omegaRelativeScale vs q (omegaRelativeBoundaryClass vs h))
      simp only [omegaRelativeAdd_class, omegaRelativeScale_class]
      apply congrArg (omegaRelativeBoundaryClass vs)
      funext v
      exact left_distrib _ _ _

/-- Addition of scalars distributes over a relative terminal class. -/
theorem omegaRelativeAdd_scalars (vs : List (OmegaNode TreeN.zero))
    (a b : QStar) (x : OmegaRelativeBoundary vs) :
    omegaRelativeScale vs (a + b) x =
      omegaRelativeAdd vs (omegaRelativeScale vs a x)
        (omegaRelativeScale vs b x) := by
  induction x using Quot.ind with
  | _ g =>
    change omegaRelativeScale vs (a+b) (omegaRelativeBoundaryClass vs g) = omegaRelativeAdd vs (omegaRelativeScale vs a (omegaRelativeBoundaryClass vs g)) (omegaRelativeScale vs b (omegaRelativeBoundaryClass vs g))
    simp only [omegaRelativeAdd_class, omegaRelativeScale_class]
    apply congrArg (omegaRelativeBoundaryClass vs)
    funext v
    exact right_distrib _ _ _

end Rootless
end LocalStar
