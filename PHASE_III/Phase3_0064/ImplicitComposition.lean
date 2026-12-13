import ConsolidatedRun2.B05ImplicitComposition

open CSR CRing TField TOField
namespace LocalStar.Rootless

private theorem p3bn_den_expand (s t d : QStar) :
    (𝟙+s*d)*(𝟙+t*d) = 𝟙+d*(s+t+s*t*d) := by
  calc
    _ = (𝟙+s*d)+(t*d+(s*d)*(t*d)) := by rw [left_distrib,mul_one,right_distrib,one_mul]
    _ = 𝟙+(s*d+(t*d+(s*d)*(t*d))) := add_assoc _ _ _
    _ = 𝟙+((s*d+t*d)+(s*d)*(t*d)) := by rw [add_assoc (s*d) (t*d) ((s*d)*(t*d))]
    _ = 𝟙+((s+t)*d+(s*t*d)*d) := by
      rw [← right_distrib s t d, ← mul_assoc (s*d) t d, mul_assoc s d t, mul_comm d t, ← mul_assoc s t d]
    _ = 𝟙+d*(s+t+s*t*d) := by rw [mul_comm d (s+t+s*t*d),right_distrib (s+t) (s*t*d) d]

theorem p3bn_implicit_parameter_unique (s t d u : QStar) (hd : d ≠ 𝟘)
    (h : (𝟙+s*d)*(𝟙+t*d) = 𝟙+u*d) : u = s+t+s*t*d := by
  rw [p3bn_den_expand,mul_comm u d] at h
  exact (mul_left_cancel' hd (CRing.add_left_cancel h)).symm

theorem p3bn_implicit_no_common_parameter (s t d e u : QStar)
    (hs : s ≠ 𝟘) (ht : t ≠ 𝟘) (hd : d ≠ 𝟘) (he : e ≠ 𝟘) (hne : d ≠ e)
    (h1 : (𝟙+s*d)*(𝟙+t*d) = 𝟙+u*d)
    (h2 : (𝟙+s*e)*(𝟙+t*e) = 𝟙+u*e) : False := by
  have h := (p3bn_implicit_parameter_unique s t d u hd h1).symm.trans
    (p3bn_implicit_parameter_unique s t e u he h2)
  exact hne (mul_left_cancel' (mul_ne_zero' hs ht) (CRing.add_left_cancel h))

private theorem p3bn_implicit_den_eq (s t d u : QStar)
    (hs : 𝟙+s*d ≠ 𝟘) (ht : 𝟙+t*d ≠ 𝟘) (hu : 𝟙+u*d ≠ 𝟘)
    (h : inv (𝟙+s*d)*inv (𝟙+t*d) = inv (𝟙+u*d)) :
    (𝟙+s*d)*(𝟙+t*d) = 𝟙+u*d := by
  rw [← inv_mul_distrib hs ht] at h
  have hh := congrArg (fun x : QStar => inv x) h
  rw [TOField.inv_inv' (mul_ne_zero' hs ht),TOField.inv_inv' hu] at hh
  exact hh

theorem p3bn_implicit_steps_no_common_parameter (q n m : TreeN) (s t u : QStar)
    (hs : 𝟘 < s) (ht : 𝟘 < t) (hu : 𝟘 ≤ u)
    (hn : 𝟘 < omegaHaarDepthRate q n) (hm : 𝟘 < omegaHaarDepthRate q m)
    (hne : omegaHaarDepthRate q n ≠ omegaHaarDepthRate q m)
    (h1 : r186ImplicitFactor s q n * r186ImplicitFactor t q n = r186ImplicitFactor u q n)
    (h2 : r186ImplicitFactor s q m * r186ImplicitFactor t q m = r186ImplicitFactor u q m) : False := by
  have den (v d : QStar) (hv : 𝟘 ≤ v) (hd : 𝟘 ≤ d) : 𝟙+v*d ≠ 𝟘 :=
    ne_zero_of_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hv hd)))
  exact p3bn_implicit_no_common_parameter s t _ _ u (ne_zero_of_pos hs) (ne_zero_of_pos ht)
    (ne_zero_of_pos hn) (ne_zero_of_pos hm) hne
    (p3bn_implicit_den_eq s t _ u (den s _ (le_of_lt hs) (le_of_lt hn))
      (den t _ (le_of_lt ht) (le_of_lt hn)) (den u _ hu (le_of_lt hn)) h1)
    (p3bn_implicit_den_eq s t _ u (den s _ (le_of_lt hs) (le_of_lt hm))
      (den t _ (le_of_lt ht) (le_of_lt hm)) (den u _ hu (le_of_lt hm)) h2)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bn_implicit_parameter_unique
#print axioms LocalStar.Rootless.p3bn_implicit_no_common_parameter

#print axioms LocalStar.Rootless.p3bn_implicit_steps_no_common_parameter
