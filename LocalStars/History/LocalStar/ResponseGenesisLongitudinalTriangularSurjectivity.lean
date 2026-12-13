module

public import LocalStar.ResponseGenesisLongitudinalSixIndependenceDerived

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj14_inv_right (x z : QStar) (hz : z ≠ 𝟘) :
    (x * inv z) * z = x := by
  rw [mul_assoc, inv_mul_self hz, mul_one]

theorem b23aj14_cancel_right (x y z : QStar) (hz : z ≠ 𝟘) :
    ((x + -y) * inv z) * z + y = x := by
  calc
    ((x + -y) * inv z) * z + y =
        (x + -y) * (inv z * z) + y := by rw [mul_assoc]
    _ = (x + -y) * 𝟙 + y := by rw [inv_mul_self hz]
    _ = x := by rw [mul_one, sub_add_cancel']

theorem b23aj14_triangular_solve
    (p q r s t : QStar)
    (hp : p ≠ 𝟘) (hq : q ≠ 𝟘) (hr : r ≠ 𝟘)
    (u v w : QStar) :
    ∃ d e f : QStar,
      e * p = u ∧ d * q + e * s = v ∧ e * t + f * r = w := by
  let e : QStar := u * inv p
  let d : QStar := (v + -(e * s)) * inv q
  let f : QStar := (w + -(e * t)) * inv r
  have he : e * p = u :=
    b23aj14_inv_right u p hp
  have hd : d * q + e * s = v :=
    b23aj14_cancel_right v (e * s) q hq
  have hf : e * t + f * r = w := by
    calc
      e * t + f * r = f * r + e * t := add_comm _ _
      _ = w := b23aj14_cancel_right w (e * t) r hr
  exact ⟨d, e, f, he, hd, hf⟩

theorem b23aj14_zero_first (d e f : QStar) :
    b23aj4Six 𝟘 𝟘 𝟘 d e f = b23aj4Second d e f := by
  funext u
  funext v
  change ((𝟘 * b23ajW12 u v + 𝟘 * b23ajW23 u v) +
      𝟘 * b23ajW34 u v) + b23aj4Second d e f u v =
    b23aj4Second d e f u v
  simp only [zero_mul, zero_add]

theorem b23aj14_three_evals_surjective (u v w : QStar) :
    ∃ d e f : QStar,
      b23aj4F14_24 (b23aj4Second d e f) = u ∧
      b23aj4F13_23 (b23aj4Second d e f) = v ∧
      b23aj4F24_34 (b23aj4Second d e f) = w := by
  obtain ⟨d, e, f, he, hd, hf⟩ :=
    b23aj14_triangular_solve aj13p aj13q aj13r aj13s aj13t
      b23aj13_p_nonzero b23aj13_q_nonzero b23aj13_r_nonzero u v w
  refine ⟨d, e, f, ?_, ?_, ?_⟩
  · have h := b23aj13_eval14 𝟘 𝟘 𝟘 d e f
    rw [b23aj14_zero_first] at h
    exact h.trans he
  · have h := b23aj13_eval13 𝟘 𝟘 𝟘 d e f
    rw [b23aj14_zero_first] at h
    exact h.trans hd
  · have h := b23aj13_eval24 𝟘 𝟘 𝟘 d e f
    rw [b23aj14_zero_first] at h
    exact h.trans hf

theorem b23aj14_match_three (X : Op four) :
    ∃ d e f : QStar,
      b23aj4F14_24 (b23aj4Second d e f) = b23aj4F14_24 X ∧
      b23aj4F13_23 (b23aj4Second d e f) = b23aj4F13_23 X ∧
      b23aj4F24_34 (b23aj4Second d e f) = b23aj4F24_34 X :=
  b23aj14_three_evals_surjective
    (b23aj4F14_24 X) (b23aj4F13_23 X) (b23aj4F24_34 X)

end PLie
end LocalStar
