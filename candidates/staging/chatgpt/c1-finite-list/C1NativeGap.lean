import Rootless_Global.G708HaarAlgebraComplexClassification
import Rootless_Global.G603MarkedShellSpinAction
import Phase3_0100.GlobalCommutant

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy

variable (p : OmegaNode TreeN.zero)

local notation "V" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "E" => omegaHaarCompletion_energy p

theorem c1_quarter_orthogonal (J : V → V)
    (hJ : ∀ x y, B (J x) (J y) = B x y)
    (hsq : ∀ x, J (J x) = omegaHaarCompletion_neg p x) (x : V) :
    B x (J x) = 𝟘 := by
    apply r166Real_eq_neg_zero
    calc
        B x (J x) = B (J x) (J (J x)) := (hJ x (J x)).symm
        _ = -B x (J x) := by
            rw [hsq, omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_comm p (J x) x]

theorem c1_error_on_eigenline (J : V → V)
    (hJ : ∀ x y, B (J x) (J y) = B x y)
    (hsq : ∀ x, J (J x) = omegaHaarCompletion_neg p x)
    (x : V) (hx : B x x = 𝟙) (s : TreeR QStar) :
    E (D (omegaHaarCompletion_scale p s x) (J x)) = s * s + 𝟙 := by
    have hz := c1_quarter_orthogonal p J hJ hsq x
    have hz' := (omegaHaarCompletion_pair_comm p (J x) x).trans hz
    rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
        hJ, hx, hz, hz', mul_one, mul_zero, neg_zero, add_zero, zero_add, neg_neg]

theorem c1_native_distance_witness (J : V → V)
    (hJ : ∀ x y, B (J x) (J y) = B x y)
    (hsq : ∀ x, J (J x) = omegaHaarCompletion_neg p x)
    (X : R181ResponseExpr) :
    ∃ x : V, B x x = 𝟙 ∧ 𝟙 ≤ E (D (r181ResponseEval p X x) (J x)) := by
    let x := r163EdgeUnit p (p, r185ExprArityBound X)
    have hx : B x x = 𝟙 := r163EdgeUnit_pair_self p _
    obtain ⟨s, hs⟩ := r185Expr_real_eigenline p p X
    change r181ResponseEval p X x = omegaHaarCompletion_scale p s x at hs
    refine ⟨x, hx, ?_⟩
    rw [hs, c1_error_on_eigenline p J hJ hsq x hx]
    have h := TreeR.add_le_add_right (𝟙 : TreeR QStar) (omegaReal_square_nonneg s)
    rw [zero_add] at h
    exact h

theorem c1_native_distance_attained (J : V → V)
    (hJ : ∀ x y, B (J x) (J y) = B x y) :
    ∃ X : R181ResponseExpr, ∀ x : V, E (D (r181ResponseEval p X x) (J x)) = E x := by
    refine ⟨.scale 𝟘 .unit, ?_⟩
    intro x
    change E (D (omegaHaarCompletion_scale p 𝟘 x) (J x)) = _
    rw [omegaHaarCompletion_scale_zero, ← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_zero_left,
        omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right,
        hJ, zero_add, zero_add, neg_neg, omegaHaarCompletion_pair_self]

theorem c1_native_bicommutant (J : V → V)
    (hJ : ∀ x y, B (J x) (J y) = B x y)
    (hsq : ∀ x, J (J x) = omegaHaarCompletion_neg p x)
    (T : R165Endo p) (hc : R181SectorCommutant p T)
    (ha : ∀ x y, T (omegaHaarCompletion_add p x y) = omegaHaarCompletion_add p (T x) (T y))
    (hs : ∀ r x, T (omegaHaarCompletion_scale p r x) = omegaHaarCompletion_scale p r (T x))
    (x : V) : T (J x) = J (T x) := by
    have skew (u v : V) : B u (J v) = -(B (J u) v) := by
        rw [← hJ u (J v), hsq, omegaHaarCompletion_pair_neg_right]
    rw [p3cx_global_real_commutant_scalar p T hc ha hs (J x),
        p3cx_global_real_commutant_scalar p T hc ha hs x]
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_scale_right, skew, skew,
        omegaHaarCompletion_pair_scale_right, mul_neg]

end LocalStar.Rootless
