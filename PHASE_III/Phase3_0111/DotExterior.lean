import Phase3_0093.DynamicSchur
import Phase3_0109.NestedIncrement
import Rootless_Global.G696HaarCriticalGreenResistance
import Rootless_Global.G702HaarResponseRankOne

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy PolyId

private def X : PE := PE.var TreeN.zero
private def Y : PE := PE.var TreeN.one
private def Z : PE := PE.var TreeN.two
private def W : PE := PE.var (TreeN.succ TreeN.two)

private theorem cauchy_cert :
    polyCheck ((PE.one + -(X*Z))*(PE.one + -(Y*Z)) +
        -((PE.one + -(X*Y))*(PE.one + -(Z*Z))))
      ((X + -Z)*(Y + -Z)) = true := by
    decide +kernel

theorem cnna110_cauchy_numerator (x y z : QStar) :
    (𝟙 + -(x*z))*(𝟙 + -(y*z)) + -((𝟙 + -(x*y))*(𝟙 + -(z*z))) =
      (x + -z)*(y + -z) :=
    polyCheck_sound (lookup [x,y,z]) cauchy_cert

private theorem ritz_cert :
    polyCheck (X + -(Y + Z + -W)) ((X + -Z) + -(Y + -W)) = true := by
    decide +kernel

theorem cnna110_ritz_square (o : OmegaNode TreeN.zero)
    (D : R165Endo o) (x y : OmegaHaarNamedEnergyCompletion o)
    (hD : D (omegaHaarCompletion_difference o x y) =
      omegaHaarCompletion_difference o (D x) (D y)) :
    let H := omegaHaarCompletion_pair o
    let e := omegaHaarCompletion_difference o x y
    H x (D x) + -(H y (D x) + H x (D y) + -H y (D y)) = H e (D e) := by
    dsimp only
    rw [hD,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
    exact polyCheck_sound (lookup [omegaHaarCompletion_pair o x (D x),
        omegaHaarCompletion_pair o y (D x),omegaHaarCompletion_pair o x (D y),
        omegaHaarCompletion_pair o y (D y)]) ritz_cert

theorem cnna110_cross_base_shared_partner (o : OmegaNode TreeN.zero)
    (a d q : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE d a)
    (x y : OmegaHaarNamedEnergyCompletion o) (c : TreeR QStar)
    (hy : omegaHaarCompletion_reminimize o a y = y)
    (hx : omegaHaarCompletion_reminimize o a (omegaHaarCompletion_reminimize o q x) =
      omegaHaarCompletion_scale o c x) :
    let P := omegaHaarCompletion_reminimize o
    let H := omegaHaarCompletion_pair o
    let f := omegaHaarCompletion_difference o
    H (f (P q x) (P a (P q x))) (f (P q y) (P d (P q y))) =
      (c + -(c*c)) * H x y := by
    dsimp only
    rw [p3dg_nested_residual_pair o a d ha, hx,
      omegaHaarCompletion_pair_scale_left]
    have hproj : omegaHaarCompletion_pair o (omegaHaarCompletion_reminimize o q x) y =
        c * omegaHaarCompletion_pair o x y := by
      calc
        _ = omegaHaarCompletion_pair o (omegaHaarCompletion_reminimize o q x)
            (omegaHaarCompletion_reminimize o a y) := by rw [hy]
        _ = _ := by
          rw [← omegaHaarCompletion_reminimize_selfAdjoint, hx,
            omegaHaarCompletion_pair_scale_left]
    rw [← omegaHaarCompletion_reminimize_selfAdjoint o q (omegaHaarCompletion_reminimize o q x),
      omegaHaarCompletion_reminimize_idem, hproj,
      ← omegaHaarCompletion_reminimize_selfAdjoint o q x, hproj,
      ← mul_assoc, ← neg_mul, ← right_distrib]

theorem response_moment_weight_pos (p : QStar) (h : 𝟙 < p) :
    𝟘 < ((p + -𝟙)*(p + -𝟙))*inv (p*p*p + -𝟙)*inv (p*p) := by
    have hp : (𝟘 : QStar) < p := lt_trans zero_lt_one h
    have hn := add_lt_add_right (-𝟙) h
    rw [add_neg_cancel] at hn
    have hsq := mul_lt_mul_of_pos_right hp h
    rw [one_mul] at hsq
    have hcu := mul_lt_mul_of_pos_right hp hsq
    have hd := add_lt_add_right (-𝟙) (lt_trans h (lt_trans hsq hcu))
    rw [add_neg_cancel] at hd
    exact mul_pos (mul_pos (mul_pos hn hn) (inv_pos hd)) (inv_pos (mul_pos hp hp))

theorem response_outer_read_square (p : OmegaNode TreeN.zero)
    (u v : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r184Outer p u u v) v =
      omegaHaarCompletion_pair p u v * omegaHaarCompletion_pair p u v := by
    unfold r184Outer
    rw [omegaHaarCompletion_pair_scale_left]

theorem response_shifted_residual_reduction (p : OmegaNode TreeN.zero)
    (a : OmegaHaarAnchorIndex) (u x y : OmegaHaarNamedEnergyCompletion p) (c : TreeR QStar)
    (hu : omegaHaarCompletion_reminimize p a u = u) :
    let E := omegaHaarCompletion_pair p
    let D := omegaHaarCompletion_difference p
    let S := omegaHaarCompletion_scale p
    let P := omegaHaarCompletion_reminimize p
    E (D u (S c x)) (D y (P a y)) =
      -(c * (E x y + - E x (P a y))) := by
    dsimp only
    have hz : omegaHaarCompletion_pair p u
        (omegaHaarCompletion_difference p y (omegaHaarCompletion_reminimize p a y)) = 𝟘 := by
        rw [omegaHaarCompletion_pair_difference_right,
            ← omegaHaarCompletion_reminimize_selfAdjoint, hu, add_neg_cancel]
    rw [omegaHaarCompletion_pair_difference_left, hz, zero_add,
        omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_difference_right]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnna110_cauchy_numerator
#print axioms LocalStar.Rootless.cnna110_ritz_square
#print axioms LocalStar.Rootless.cnna110_cross_base_shared_partner
#print axioms LocalStar.Rootless.response_moment_weight_pos
#print axioms LocalStar.Rootless.response_outer_read_square
#print axioms LocalStar.Rootless.response_shifted_residual_reduction
