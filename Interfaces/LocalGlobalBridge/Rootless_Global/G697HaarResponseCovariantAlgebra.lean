import Rootless_Global.G692HaarResponseAlgebraLinear
import Rootless_Global.G568HaarResponseCovariance
import Rootless_Global.G668HaarSectorFiniteSupportObstruction

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId

theorem r182ResponseEval_rebase (p t : OmegaNode TreeN.zero) (X : R181ResponseExpr) :
    ∀ U, omegaHaarCompletion_rebase p t (r181ResponseEval p X U) =
      r181ResponseEval t X (omegaHaarCompletion_rebase p t U) := by
  induction X with
  | unit => intro U; rfl
  | sector a => exact omegaHaarCompletion_reminimize_rebase p t a
  | sum X Y hx hy =>
    intro U
    change omegaHaarCompletion_rebase p t (omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p Y U)) = _
    rw [omegaHaarCompletion_rebase_add,hx,hy] <;> rfl
  | scale r X hx =>
    intro U
    change omegaHaarCompletion_rebase p t (omegaHaarCompletion_scale p r (r181ResponseEval p X U)) = _
    rw [omegaHaarCompletion_rebase_scale,hx] <;> rfl
  | product X Y hx hy =>
    intro U
    change omegaHaarCompletion_rebase p t (r181ResponseEval p X (r181ResponseEval p Y U)) = _
    rw [hx,hy] <;> rfl

theorem r182ResponseRel_rebase (p t : OmegaNode TreeN.zero) (X Y : R181ResponseExpr)
    (h : r181ResponseRel p X Y) : r181ResponseRel t X Y := by
  change r181ResponseEval p X = r181ResponseEval p Y at h
  funext U
  have hu : omegaHaarCompletion_rebase p t (omegaHaarCompletion_rebase t p U) = U := by
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
  have hx := r182ResponseEval_rebase p t X (omegaHaarCompletion_rebase t p U)
  have hy := r182ResponseEval_rebase p t Y (omegaHaarCompletion_rebase t p U)
  rw [hu,h] at hx
  rw [hu] at hy
  exact hx.symm.trans hy

def r182AlgebraRebase (p t : OmegaNode TreeN.zero) : R181ResponseAlgebra p → R181ResponseAlgebra t :=
  Quot.lift (fun X => r181AlgebraClass t X) (fun X Y h => Quot.sound (r182ResponseRel_rebase p t X Y h))

theorem r182AlgebraRebase_comp (p t s : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) :
    r182AlgebraRebase t s (r182AlgebraRebase p t A) = r182AlgebraRebase p s A := by
  induction A using Quot.inductionOn with
  | _ X => rfl

theorem r182AlgebraRebase_id (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) :
    r182AlgebraRebase p p A = A := by
  induction A using Quot.inductionOn with
  | _ X => rfl

theorem r182AlgebraRebase_mul (p t : OmegaNode TreeN.zero) (A B : R181ResponseAlgebra p) :
    r182AlgebraRebase p t (r181AlgebraMul p A B) = r181AlgebraMul t (r182AlgebraRebase p t A) (r182AlgebraRebase p t B) := by
  induction A using Quot.inductionOn with
  | _ X =>
    induction B using Quot.inductionOn with
    | _ Y => rfl

theorem r182AlgebraRebase_star (p t : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) :
    r182AlgebraRebase p t (r181AlgebraStar p A) = r181AlgebraStar t (r182AlgebraRebase p t A) := by
  induction A using Quot.inductionOn with
  | _ X => rfl

theorem r182AlgebraRebase_rep (p t : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (r181AlgebraRep p A U) =
      r181AlgebraRep t (r182AlgebraRebase p t A) (omegaHaarCompletion_rebase p t U) := by
  induction A using Quot.inductionOn with
  | _ X => exact r182ResponseEval_rebase p t X U

theorem r182Commutant_finiteRange_annihilatesSector (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (hT : R181SectorCommutant p T) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : ∀ U, r178FiniteSupported p F (T U)) (a : OmegaHaarAnchorIndex) (U : OmegaHaarNamedEnergyCompletion p) :
    T (omegaHaarCompletion_reminimize p a U) = omegaHaarCompletion_zero p := by
  rw [hT a U]
  apply r178Sector_finite_output_zero p a F (T U)
  rw [← hT a U]
  exact hF _

theorem r182Commutant_no_finiteRange_complex (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (hT : R181SectorCommutant p T) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : ∀ U, r178FiniteSupported p F (T U)) (a : OmegaHaarAnchorIndex) (U : OmegaHaarNamedEnergyCompletion p)
    (hU : omegaHaarCompletion_reminimize p a U = U) (hne : U ≠ omegaHaarCompletion_zero p)
    (h0 : T (omegaHaarCompletion_zero p) = omegaHaarCompletion_zero p) :
    T (T U) ≠ omegaHaarCompletion_neg p U := by
  have h := r182Commutant_finiteRange_annihilatesSector p T hT F hF a U
  rw [hU] at h
  rw [h,h0]
  intro he
  apply hne
  apply omegaHaarCompletion_pair_ext p
  intro C
  have hh := congrArg (omegaHaarCompletion_pair p C) he
  rw [omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_neg_right] at hh
  have hh' := congrArg (fun r : TreeR QStar => -r) hh
  rw [neg_zero,neg_neg] at hh'
  rw [omegaHaarCompletion_pair_zero_right,← hh']

end Rootless
end LocalStar
