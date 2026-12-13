import Rootless_Global.G598HaarHalfAnglePlane
import Rootless_Global.G562HaarConcreteNoncommutativity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

inductive R181ResponseExpr where
  | unit
  | sector (a : OmegaHaarAnchorIndex)
  | sum (X Y : R181ResponseExpr)
  | scale (r : TreeR QStar) (X : R181ResponseExpr)
  | product (X Y : R181ResponseExpr)

def r181ResponseEval (p : OmegaNode TreeN.zero) : R181ResponseExpr → R165Endo p
  | .unit => id
  | .sector a => omegaHaarCompletion_reminimize p a
  | .sum X Y => fun U => omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p Y U)
  | .scale r X => fun U => omegaHaarCompletion_scale p r (r181ResponseEval p X U)
  | .product X Y => fun U => r181ResponseEval p X (r181ResponseEval p Y U)

def r181ResponseStar : R181ResponseExpr → R181ResponseExpr
  | .unit => .unit
  | .sector a => .sector a
  | .sum X Y => .sum (r181ResponseStar X) (r181ResponseStar Y)
  | .scale r X => .scale r (r181ResponseStar X)
  | .product X Y => .product (r181ResponseStar Y) (r181ResponseStar X)

theorem r181ResponseStar_involutive (X : R181ResponseExpr) : r181ResponseStar (r181ResponseStar X) = X := by
  induction X with
  | unit => rfl
  | sector a => rfl
  | sum X Y hx hy =>
    change R181ResponseExpr.sum (r181ResponseStar (r181ResponseStar X)) (r181ResponseStar (r181ResponseStar Y)) = _
    rw [hx,hy]
  | scale r X hx =>
    change R181ResponseExpr.scale r (r181ResponseStar (r181ResponseStar X)) = _
    rw [hx]
  | product X Y hx hy =>
    change R181ResponseExpr.product (r181ResponseStar (r181ResponseStar X)) (r181ResponseStar (r181ResponseStar Y)) = _
    rw [hx,hy]

theorem r181ResponseStar_pair (p : OmegaNode TreeN.zero) (X : R181ResponseExpr) :
    ∀ U V, omegaHaarCompletion_pair p (r181ResponseEval p X U) V =
      omegaHaarCompletion_pair p U (r181ResponseEval p (r181ResponseStar X) V) := by
  induction X with
  | unit => intro U V; rfl
  | sector a => exact omegaHaarCompletion_reminimize_selfAdjoint p a
  | sum X Y hx hy =>
    intro U V
    change omegaHaarCompletion_pair p (omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p Y U)) V =
      omegaHaarCompletion_pair p U (omegaHaarCompletion_add p (r181ResponseEval p (r181ResponseStar X) V) (r181ResponseEval p (r181ResponseStar Y) V))
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,hx,hy]
  | scale r X hx =>
    intro U V
    change omegaHaarCompletion_pair p (omegaHaarCompletion_scale p r (r181ResponseEval p X U)) V =
      omegaHaarCompletion_pair p U (omegaHaarCompletion_scale p r (r181ResponseEval p (r181ResponseStar X) V))
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hx]
  | product X Y hx hy =>
    intro U V
    change omegaHaarCompletion_pair p (r181ResponseEval p X (r181ResponseEval p Y U)) V =
      omegaHaarCompletion_pair p U (r181ResponseEval p (r181ResponseStar Y) (r181ResponseEval p (r181ResponseStar X) V))
    rw [hx,hy]

theorem r181ResponseEval_add (p : OmegaNode TreeN.zero) (X : R181ResponseExpr) (U V : OmegaHaarNamedEnergyCompletion p) :
    r181ResponseEval p X (omegaHaarCompletion_add p U V) =
      omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p X V) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  have h := r181ResponseStar_pair p (r181ResponseStar X)
  rw [r181ResponseStar_involutive] at h
  rw [← h C _,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h C U,h C V]

theorem r181ResponseEval_scale (p : OmegaNode TreeN.zero) (X : R181ResponseExpr) (r : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) : r181ResponseEval p X (omegaHaarCompletion_scale p r U) =
      omegaHaarCompletion_scale p r (r181ResponseEval p X U) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  have h := r181ResponseStar_pair p (r181ResponseStar X)
  rw [r181ResponseStar_involutive] at h
  rw [← h C _,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,h C U]

theorem r181ResponseEval_star_congr (p : OmegaNode TreeN.zero) (X Y : R181ResponseExpr)
    (h : r181ResponseEval p X = r181ResponseEval p Y) :
    r181ResponseEval p (r181ResponseStar X) = r181ResponseEval p (r181ResponseStar Y) := by
  funext U
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← r181ResponseStar_pair p X C U,← r181ResponseStar_pair p Y C U,h]

theorem r181ResponseEval_sector_idem (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    r181ResponseEval p (.product (.sector a) (.sector a)) = r181ResponseEval p (.sector a) := by
  funext U
  exact omegaHaarCompletion_reminimize_idem p a U

theorem r181ResponseEval_noncommuting (p : OmegaNode TreeN.zero) :
    ∃ X Y : R181ResponseExpr, r181ResponseEval p (.product X Y) ≠ r181ResponseEval p (.product Y X) := by
  obtain ⟨a,b,U,h⟩ := omegaHaarCompletion_has_noncommuting_sectors p
  refine ⟨.sector a,.sector b,?_⟩
  intro he
  apply h
  unfold omegaHaarCompletion_commutator
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mpr
  exact congrFun he U

end Rootless
end LocalStar
