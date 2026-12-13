import Phase3_0015.FullCouplingObstruction
import Phase3_0006.ChainHilbert
import Foundation.RealListSums
import Rootless_Global.G554HaarCompletionScalarPairing
import LocalStar.ZornCoord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

private theorem p3o_square_weight_cert : polyCheck
    ((PE.var i2*PE.var i3)*(((PE.var i0*PE.var i1)*PE.var i4)*((PE.var i0*PE.var i1)*PE.var i4)))
    ((((PE.var i0*PE.var i0)*PE.var i2)*((PE.var i1*PE.var i1)*PE.var i3))*(PE.var i4*PE.var i4)) = true := by decide +kernel

private theorem p3o_square_weight_alg (a c d f r : TreeR QStar) :
    (d*f)*(((a*c)*r)*((a*c)*r)) = (((a*a)*d)*((c*c)*f))*(r*r) :=
  polyCheck_sound (ρ := lookup [a,c,d,f,r]) p3o_square_weight_cert

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "s" => p3fUnitScale b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "w" => p3oRawWeight b (x::ρ)

theorem p3o_normalized_transfer (T : H → H) (hs : ∀ a X, T (S a X) = S a (T X)) (i j : TreeN) :
    E (e j) (T (e i)) = (s i*s j)*E (D j) (T (D i)) := by
  unfold p3fUnitIncrement
  rw [hs,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc,mul_comm (s j) (s i)]

theorem p3o_raw_square_transfer (T : H → H) (hs : ∀ a X, T (S a X) = S a (T X)) (i j : TreeN) :
    w i j * (E (e j) (T (e i)) * E (e j) (T (e i))) = E (D j) (T (D i)) * E (D j) (T (D i)) := by
  rw [p3o_normalized_transfer o b x ρ T hs i j]
  unfold p3oRawWeight
  rw [TreeR.ofQ_mul,p3o_square_weight_alg,p3f_unit_scale_certificate,p3f_unit_scale_certificate,one_mul,one_mul]

def p3oRawQuadraticScore (I : List TreeN) (T : H → H) : TreeR QStar :=
  SComplex.sumRL I (fun i => SComplex.sumRL I (fun j => E (D j) (T (D i))*E (D j) (T (D i))))

def p3oNormalizedQuadraticScore (I : List TreeN) (T : H → H) : TreeR QStar :=
  SComplex.sumRL I (fun i => SComplex.sumRL I (fun j => w i j * (E (e j) (T (e i))*E (e j) (T (e i)))))

theorem p3o_quadratic_score_eq (I : List TreeN) (T : H → H) (hs : ∀ a X, T (S a X) = S a (T X)) :
    p3oNormalizedQuadraticScore o b x ρ I T = p3oRawQuadraticScore o b x ρ I T := by
  unfold p3oNormalizedQuadraticScore p3oRawQuadraticScore
  apply SComplex.sumRL_congr
  intro i hi
  apply SComplex.sumRL_congr
  intro j hj
  exact p3o_raw_square_transfer o b x ρ T hs i j

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3o_normalized_transfer
#print axioms LocalStar.Rootless.p3o_raw_square_transfer
#print axioms LocalStar.Rootless.p3oRawQuadraticScore
#print axioms LocalStar.Rootless.p3oNormalizedQuadraticScore
#print axioms LocalStar.Rootless.p3o_quadratic_score_eq
