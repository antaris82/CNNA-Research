import Phase3_0064.ImplicitComposition

open CSR CRing TField TOField
namespace LocalStar.Rootless

theorem p3bs_implicit_extract (q : TreeN) (w : Word (Child q)) (s t u : QStar)
    (hs : 𝟘 ≤ s) (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (h : ∀ X : OmegaHaarCompletion q hq,
      r186ImplicitStep s hs hq hp (r186ImplicitStep t ht hq hp X) = r186ImplicitStep u hu hq hp X) :
    r186ImplicitFactor s q (Word.depth w) * r186ImplicitFactor t q (Word.depth w) = r186ImplicitFactor u q (Word.depth w) := by
  have he := h (Energy.embed (omegaHaarWeightedForm q hq) (GlobalOp.pointPot w))
  unfold r186ImplicitStep at he
  simp only [omegaHaarCompletedMultiplier_embed] at he
  have hw := ((Energy.embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mp he) w
  change r186ImplicitFactor s q (Word.depth w) *
      (r186ImplicitFactor t q (Word.depth w) * (GlobalOp.pointPot w).fn w) =
    r186ImplicitFactor u q (Word.depth w) * (GlobalOp.pointPot w).fn w at hw
  simp only [GlobalOp.pointPot_self,mul_one] at hw
  exact hw

theorem p3bs_implicit_operator_no_common (q : TreeN) (v w : Word (Child q)) (s t u : QStar)
    (hs : 𝟘 < s) (ht : 𝟘 < t) (hu : 𝟘 ≤ u)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (hv : 𝟘 < omegaHaarDepthRate q (Word.depth v)) (hw : 𝟘 < omegaHaarDepthRate q (Word.depth w))
    (hne : omegaHaarDepthRate q (Word.depth v) ≠ omegaHaarDepthRate q (Word.depth w)) :
    ¬ (∀ X : OmegaHaarCompletion q hq,
      r186ImplicitStep s (le_of_lt hs) hq hp (r186ImplicitStep t (le_of_lt ht) hq hp X) = r186ImplicitStep u hu hq hp X) := by
  intro h
  exact p3bn_implicit_steps_no_common_parameter q _ _ s t u hs ht hu hv hw hne
    (p3bs_implicit_extract q v s t u (le_of_lt hs) (le_of_lt ht) hu hq hp h)
    (p3bs_implicit_extract q w s t u (le_of_lt hs) (le_of_lt ht) hu hq hp h)

theorem p3bs_implicit_nonunary_no_common (b : TreeN) (s t u : QStar)
    (hs : 𝟘 < s) (ht : 𝟘 < t) (hu : 𝟘 ≤ u)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    ¬ (∀ X : OmegaHaarCompletion (TreeN.succ (TreeN.succ b)) hq,
      r186ImplicitStep s (le_of_lt hs) hq hp (r186ImplicitStep t (le_of_lt ht) hq hp X) = r186ImplicitStep u hu hq hp X) := by
  let q := TreeN.succ (TreeN.succ b)
  let c : Child q := Child.first (TreeN.zero_lt_succ (TreeN.succ b))
  let d : QStar := natCast q + -𝟙
  have hd : 𝟘 < d := omegaHaarBranching_sub_one_pos b
  have h1 : omegaHaarDepthRate q (Word.depth [c]) = d := by
    change d * 𝟙 = d
    exact mul_one _
  have h2 : omegaHaarDepthRate q (Word.depth [c,c]) = d * natCast q := by
    change d * (natCast q * 𝟙) = d * natCast q
    rw [mul_one]
  have hlt : d < d * natCast q := by
    have he : d * natCast q = d + d*d := by
      change d * natCast q = d + d*(natCast q + -𝟙)
      rw [left_distrib,mul_neg,mul_one,add_left_comm,add_neg_cancel,add_zero]
    rw [he]
    exact lt_add_of_pos_right (mul_pos hd hd)
  apply p3bs_implicit_operator_no_common q [c] [c,c] s t u hs ht hu hq hp
  · rw [h1]; exact hd
  · rw [h2]; exact mul_pos hd hq
  · rw [h1,h2]; exact ne_of_lt hlt

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bs_implicit_extract
#print axioms LocalStar.Rootless.p3bs_implicit_operator_no_common
#print axioms LocalStar.Rootless.p3bs_implicit_nonunary_no_common
