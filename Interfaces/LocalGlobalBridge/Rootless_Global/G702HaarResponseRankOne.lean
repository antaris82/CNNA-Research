import Rootless_Global.G697HaarResponseCovariantAlgebra
import Rootless_Global.G699HaarFiniteResponseCommutant

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r184Outer (p : OmegaNode TreeN.zero) (u v : OmegaHaarNamedEnergyCompletion p) : R165Endo p :=
  fun x => omegaHaarCompletion_scale p (omegaHaarCompletion_pair p v x) u

theorem r184Outer_product (p : OmegaNode TreeN.zero) (u v w z x : OmegaHaarNamedEnergyCompletion p) :
    r184Outer p u v (r184Outer p w z x) =
      omegaHaarCompletion_scale p (omegaHaarCompletion_pair p v w) (r184Outer p u z x) := by
  unfold r184Outer
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_scale_mul,
    mul_comm (omegaHaarCompletion_pair p z x) (omegaHaarCompletion_pair p v w)]

theorem r184Outer_adjoint (p : OmegaNode TreeN.zero) (u v x y : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r184Outer p u v x) y = omegaHaarCompletion_pair p x (r184Outer p v u y) := by
  unfold r184Outer
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p x v,mul_comm (omegaHaarCompletion_pair p v x) (omegaHaarCompletion_pair p u y)]

theorem r184Commutant_line (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (hT : R181SectorCommutant p T)
    (ha : ∀ U V, T (omegaHaarCompletion_add p U V) = omegaHaarCompletion_add p (T U) (T V))
    (hs : ∀ r U, T (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (T U))
    (X : R181ResponseExpr) (u : OmegaHaarNamedEnergyCompletion p) (t : TreeR QStar)
    (hn : t * omegaHaarCompletion_pair p u u = 𝟙)
    (hX : ∀ x, r181ResponseEval p X x = omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p u x) u) :
    ∃ c : TreeR QStar, T u = omegaHaarCompletion_scale p c u := by
  have h := r181SectorCommutant_expr p T hT ha hs X u
  rw [hX u,hn,omegaHaarCompletion_scale_one,hX (T u)] at h
  exact ⟨_,h⟩

theorem r184Commutant_no_complex_of_line (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (hT : R181SectorCommutant p T)
    (ha : ∀ U V, T (omegaHaarCompletion_add p U V) = omegaHaarCompletion_add p (T U) (T V))
    (hs : ∀ r U, T (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (T U))
    (X : R181ResponseExpr) (u : OmegaHaarNamedEnergyCompletion p) (t : TreeR QStar)
    (hne : u ≠ omegaHaarCompletion_zero p)
    (hn : t * omegaHaarCompletion_pair p u u = 𝟙)
    (hX : ∀ x, r181ResponseEval p X x = omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p u x) u) :
    T (T u) ≠ omegaHaarCompletion_neg p u := by
  obtain ⟨c,hc⟩ := r184Commutant_line p T hT ha hs X u t hn hX
  have h : T (T u) = omegaHaarCompletion_scale p (c*c) u := calc
    T (T u) = T (omegaHaarCompletion_scale p c u) := congrArg T hc
    _ = omegaHaarCompletion_scale p c (T u) := hs c u
    _ = _ := by rw [hc,omegaHaarCompletion_scale_mul]
  intro he
  have hp := congrArg (omegaHaarCompletion_pair p u) (h.symm.trans he)
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right] at hp
  have hn0 : omegaHaarCompletion_pair p u u ≠ 𝟘 := fun hz => hne ((omegaHaarCompletion_pair_definite p u).mp hz)
  have hscalar : c*c = -𝟙 := TreeR.mul_left_cancel_of_ne hn0 (by
    calc
      omegaHaarCompletion_pair p u u * (c*c) = (c*c) * omegaHaarCompletion_pair p u u := mul_comm _ _
      _ = -omegaHaarCompletion_pair p u u := hp
      _ = omegaHaarCompletion_pair p u u * (-𝟙) := by rw [mul_neg,mul_one])
  have hh := omegaReal_square_nonneg c
  rw [hscalar] at hh
  have hq : (-𝟙 : QStar) < 𝟘 := by
    have hq' := TOField.neg_lt_neg (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)
    rw [neg_zero] at hq'
    exact hq'
  have hneg := TreeR.ofQ_lt_ofQ hq
  rw [TreeR.ofQ_neg,TreeR.ofQ_one,TreeR.ofQ_zero] at hneg
  exact TreeR.not_lt_of_le hh hneg

end Rootless
end LocalStar
