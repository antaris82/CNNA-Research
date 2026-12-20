import ActualRegisterSeed
import SuccessorProductObstruction

open CSR CRing TField TOField LocalStar.PolyId
namespace LocalStar.Rootless.ActualSuccessorSquareGlue
open SuccessorFactorSeparation SuccessorRationalReduction

local notation "s" => TreeN.succ
local notation "N" => OmegaNode TreeN.zero
private def cubeQ (x : QStar) : QStar := x*x*x

private theorem next_cast (b : TreeN) :
    (natCast (r248Arity (s b)) : QStar) = natCast (r248Arity b) + 𝟙 := by
  rw [← natCast_one, ← natCast_add, TreeN.add_one]

private theorem pred_cast (b : TreeN) :
    (natCast (s b) : QStar) = natCast (r248Arity b) + -𝟙 := by
  have E : (natCast (s b) : QStar)+𝟙 = natCast (r248Arity b) := by
    rw [← natCast_one, ← natCast_add, TreeN.add_one]
  rw [← E,add_assoc,add_neg_cancel,add_zero]

private theorem gap_clear (b : TreeN) :
    ffGapAdjacent b * cubeQ (natCast (r248Arity b)) = natCast (s b) := by
  unfold ffGapAdjacent cubeQ
  rw [p3cy_adjacent_lambda_exact]
  let p : QStar := natCast (r248Arity b)
  let k : QStar := natCast (s b)
  change ((inv p*inv p)*(k*inv p))*(p*p*p) = k
  let I := PE.var TreeN.zero
  let P := PE.var TreeN.one
  let K := PE.var TreeN.two
  have H : polyCheck (((I*I)*(K*I))*(P*P*P)) (K*((I*P)*(I*P)*(I*P))) = true := by
    decide +kernel
  have E : ((inv p*inv p)*(k*inv p))*(p*p*p) =
      k*((inv p*p)*(inv p*p)*(inv p*p)) := polyCheck_sound (lookup [inv p,p,k]) H
  rw [E,inv_mul_cancel' (TField.natCast_succ_ne_zero (s b)),one_mul,one_mul,mul_one]

private theorem defect_clear (b : TreeN) :
    let p : QStar := natCast (r248Arity b)
    defect b * (cubeQ p * cubeQ p) = (p+ -𝟙)*coefficient p := by
  let p : QStar := natCast (r248Arity b)
  let l := ffGapAdjacent b
  let k : QStar := natCast (s b)
  change ((𝟙+ -l)*l)*(cubeQ p*cubeQ p) = (p+ -𝟙)*coefficient p
  have E : l*cubeQ p = k := gap_clear b
  have F : k = p+ -𝟙 := pred_cast b
  rw [mul_mul_mul_comm,E,right_distrib,one_mul,neg_mul,E,F]
  let P := PE.var TreeN.zero
  let I := PE.one
  have H : polyCheck ((P*P*P + -(P+ -I))*(P+ -I))
      ((P+ -I)*(P*P*P+ -P+I)) = true := by decide +kernel
  exact polyCheck_sound (lookup [p]) H

private theorem remove_nonzero_scale (q v g h : QStar) (hv : v ≠ 𝟘)
    (E : (q*q)*g = (v*v)*h) : ((q*inv v)*(q*inv v))*g = h := by
  let Q := PE.var TreeN.zero
  let V := PE.var TreeN.one
  let U := PE.var TreeN.two
  let G := PE.var (s TreeN.two)
  let H := PE.var (s (s TreeN.two))
  have L : polyCheck (((Q*U)*(Q*U))*G) (((Q*Q)*G)*(U*U)) = true := by decide +kernel
  have R : polyCheck (((V*V)*H)*(U*U)) (H*((U*V)*(U*V))) = true := by decide +kernel
  have eL : ((q*inv v)*(q*inv v))*g = ((q*q)*g)*(inv v*inv v) :=
    polyCheck_sound (lookup [q,v,inv v,g,h]) L
  have eR : ((v*v)*h)*(inv v*inv v) = h*((inv v*v)*(inv v*v)) :=
    polyCheck_sound (lookup [q,v,inv v,g,h]) R
  rw [eL,E,eR,inv_mul_cancel' hv,one_mul,mul_one]

private theorem clear_both (x g h P Q A B : QStar) (E : (x*x)*h = g)
    (L : g*P=A) (R : h*Q=B) : (x*x)*(P*B) = A*Q := by
  rw [← R, ← L, ← E]
  let X := PE.var TreeN.zero
  let H := PE.var TreeN.one
  let U := PE.var TreeN.two
  let V := PE.var (s TreeN.two)
  have J : polyCheck ((X*X)*(U*(H*V))) ((((X*X)*H)*U)*V) = true := by decide +kernel
  exact polyCheck_sound (lookup [x,h,P,Q]) J

theorem actual_mixed_square_impossible (b : TreeN) (q : QStar) :
    (q*q)*defect (s b) ≠
      (ffExtraScale (s b) (s (s b))*ffExtraScale (s b) (s (s b)))*defect b := by
  let v := ffExtraScale (s b) (s (s b))
  let x := q*inv v
  let p : QStar := natCast (r248Arity b)
  let pp : QStar := natCast (r248Arity (s b))
  intro E
  have W : (x*x)*defect (s b) = defect b :=
    remove_nonzero_scale q v (defect (s b)) (defect b) (ff_extra_scale_ne_zero _ _) E
  have L : defect b * (cubeQ p*cubeQ p) = (p+ -𝟙)*coefficient p := defect_clear b
  have R : defect (s b) * (cubeQ pp*cubeQ pp) = (pp+ -𝟙)*coefficient pp := defect_clear (s b)
  have J := clear_both x (defect b) (defect (s b)) _ _ _ _ W L R
  change (x*x)*((cubeQ p*cubeQ p)*((pp+ -𝟙)*coefficient pp)) =
      (p+ -𝟙)*coefficient p*(cubeQ pp*cubeQ pp) at J
  have Next : pp = p+𝟙 := next_cast b
  rw [Next,add_assoc p 𝟙 (-𝟙),add_neg_cancel,add_zero,← mul_assoc (cubeQ p*cubeQ p)] at J
  unfold cubeQ at J
  exact SuccessorProductObstruction.successor_weight_ratio_not_rational_square (r248Arity b)
    (TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ b)) x J

theorem no_actual_finite_successor_word (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) :
    p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙) ≠
      ffFoilAdjacentTransport p b (s b) c (SuccessorSupport.liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙) :=
  ActualRegisterSeed.no_matching_word_of_nonsquare p b c xs (actual_mixed_square_impossible b)

end LocalStar.Rootless.ActualSuccessorSquareGlue
