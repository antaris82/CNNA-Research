import Rootless_Global.G721HaarImplicitDynamics
import LocalStar.GlobalFiniteEnd

open CSR CRing TField TOField

namespace LocalStar.Rootless.Run2B05

theorem implicit_factor_comp_lt (q n : TreeN) (s t : QStar)
    (hs : 𝟘 < s) (ht : 𝟘 < t) (hd : 𝟘 < omegaHaarDepthRate q n) :
    r186ImplicitFactor s q n * r186ImplicitFactor t q n < r186ImplicitFactor (s+t) q n := by
  let d := omegaHaarDepthRate q n
  let x := s*d
  let y := t*d
  have hx : 𝟘 < x := mul_pos hs hd
  have hy : 𝟘 < y := mul_pos ht hd
  have hxden : 𝟘 < (𝟙 : QStar) + x := lt_trans zero_lt_one (lt_add_of_pos_right hx)
  have hyden : 𝟘 < (𝟙 : QStar) + y := lt_trans zero_lt_one (lt_add_of_pos_right hy)
  have hxy : 𝟘 < x+y := lt_trans hx (lt_add_of_pos_right hy)
  have hden : 𝟘 < (𝟙 : QStar) + (x+y) := lt_trans zero_lt_one (lt_add_of_pos_right hxy)
  have hexp : (𝟙+x)*(𝟙+y) = (𝟙+(x+y)) + x*y := by
    calc
      (𝟙+x)*(𝟙+y) = (𝟙+x) + (𝟙+x)*y := by rw [left_distrib, mul_one]
      _ = (𝟙+x) + (y+x*y) := by rw [right_distrib, one_mul]
      _ = ((𝟙+x)+y) + x*y := (add_assoc _ _ _).symm
      _ = (𝟙+(x+y)) + x*y := by rw [add_assoc (𝟙 : QStar) x y]
  change inv (𝟙+x) * inv (𝟙+y) < inv (𝟙+(s+t)*d)
  rw [← inv_mul_distrib (ne_zero_of_pos hxden) (ne_zero_of_pos hyden), right_distrib s t d]
  apply inv_lt_inv hden
  rw [hexp]
  exact lt_add_of_pos_right (mul_pos hx hy)

theorem implicit_steps_differ_on_point (q : TreeN) (w : Word (Child q))
    (s t : QStar) (hs : 𝟘 < s) (ht : 𝟘 < t)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (hd : 𝟘 < omegaHaarDepthRate q (Word.depth w)) :
    let u := Energy.embed (omegaHaarWeightedForm q hq) (GlobalOp.pointPot w)
    r186ImplicitStep s (le_of_lt hs) hq hp (r186ImplicitStep t (le_of_lt ht) hq hp u) ≠
      r186ImplicitStep (s+t) (le_of_lt (lt_trans hs (lt_add_of_pos_right ht))) hq hp u := by
  dsimp only
  intro he
  unfold r186ImplicitStep at he
  simp only [omegaHaarCompletedMultiplier_embed] at he
  have hw := ((Energy.embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mp he) w
  change r186ImplicitFactor s q (Word.depth w) *
      (r186ImplicitFactor t q (Word.depth w) * (GlobalOp.pointPot w).fn w) =
    r186ImplicitFactor (s+t) q (Word.depth w) * (GlobalOp.pointPot w).fn w at hw
  simp only [GlobalOp.pointPot_self, mul_one] at hw
  exact (ne_of_lt (implicit_factor_comp_lt q (Word.depth w) s t hs ht hd)) hw

theorem exists_binary_implicit_counterexample :
    ∃ (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
        (u : OmegaHaarCompletion q hq),
      r186ImplicitStep 𝟙 (le_of_lt zero_lt_one) hq hp
        (r186ImplicitStep 𝟙 (le_of_lt zero_lt_one) hq hp u) ≠
      r186ImplicitStep (𝟙+𝟙) (le_of_lt (lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one))) hq hp u := by
  let q := TreeN.succ (TreeN.succ TreeN.zero)
  let w : Word (Child q) := [Child.first (TreeN.zero_lt_succ (TreeN.succ TreeN.zero))]
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  have hp := omegaHaarBranching_sub_one_pos TreeN.zero
  have hd : 𝟘 < omegaHaarDepthRate q (Word.depth w) := by
    change (𝟘 : QStar) < (natCast q + -𝟙) * 𝟙
    rw [mul_one]
    exact hp
  exact ⟨q, hq, le_of_lt hp, Energy.embed (omegaHaarWeightedForm q hq) (GlobalOp.pointPot w),
    implicit_steps_differ_on_point q w 𝟙 𝟙 zero_lt_one zero_lt_one hq (le_of_lt hp) hd⟩

#print axioms implicit_factor_comp_lt
#print axioms implicit_steps_differ_on_point
#print axioms exists_binary_implicit_counterexample

end LocalStar.Rootless.Run2B05
