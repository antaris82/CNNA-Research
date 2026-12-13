import Phase3_0014.DirectedCoupling
import Phase3_0006.ChainHilbert
import Phase3_0002.Lie
import Phase3_0011.MatrixUnits
import LocalStar.ZornCoord
import Phase3_0006.ComplexLie
import Phase3_0011.ResponseExpressions
import Phase3_0013.OrderedPair
import Phase3_0009.ProjectionLimits
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G556HaarCompletionProjectionGeometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

private theorem p3o_scale_skew_cert : polyCheck
    ((PE.var i0 * PE.var i1) * (PE.var i2 * PE.var i3 + -(PE.var i4 * PE.var i5)))
    ((PE.var i0 * PE.var i2) * (PE.var i1 * PE.var i3) + -((PE.var i1 * PE.var i4) * (PE.var i0 * PE.var i5))) = true := by decide +kernel

private theorem p3o_scale_skew_alg (a b c d f g : TreeR QStar) :
    (a*b)*(c*d + -(f*g)) = (a*c)*(b*d) + -((b*f)*(a*g)) :=
  polyCheck_sound (ρ := lookup [a,b,c,d,f,g]) p3o_scale_skew_cert

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "s" => p3fUnitScale b (x::ρ)
local notation "eval" => r181ResponseEval o
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice

def p3oNormalizedDirectedExpr (i j : TreeN) : R181ResponseExpr :=
  .scale (s i * s j) (p3nDirectedExpr o b x ρ i j)

theorem p3o_eval_normalized_directed (i j : TreeN) (X : H) :
    eval (p3oNormalizedDirectedExpr o b x ρ i j) X = r187OuterSkew o (e j) (e i) X := by
  change omegaHaarCompletion_scale o (s i * s j) (eval (p3nDirectedExpr o b x ρ i j) X) = _
  rw [p3n_directed_expr]
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_scale_right,p3b_outer_skew_pair,p3b_outer_skew_pair]
  unfold p3fUnitIncrement
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
  exact p3o_scale_skew_alg _ _ _ _ _ _

theorem p3o_directed_successor_unit (i : TreeN) :
    eval (p3oNormalizedDirectedExpr o b x ρ i (TreeN.succ i)) (e i) = e (TreeN.succ i) := by
  rw [p3o_eval_normalized_directed]
  exact p3f_pairJ_left o b x ρ i

theorem p3o_directed_even_J (n : TreeN) :
    eval (p3oNormalizedDirectedExpr o b x ρ (ev n) (TreeN.succ (ev n))) (R (u (ev n))) = R (J (u (ev n))) := by
  rw [p3i_pair_unit_J_odd,p3i_pair_unit_realize,p3i_pair_unit_realize,p3o_directed_successor_unit]

theorem p3o_normalized_directed_realized (i j : TreeN) (A : V) :
    eval (p3oNormalizedDirectedExpr o b x ρ i j) (R A) = R (p3kPairSkew o b x ρ j i A) := by
  rw [p3o_eval_normalized_directed,p3k_skew_outer]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3oNormalizedDirectedExpr
#print axioms LocalStar.Rootless.p3o_eval_normalized_directed
#print axioms LocalStar.Rootless.p3o_directed_successor_unit
#print axioms LocalStar.Rootless.p3o_directed_even_J
#print axioms LocalStar.Rootless.p3o_normalized_directed_realized
