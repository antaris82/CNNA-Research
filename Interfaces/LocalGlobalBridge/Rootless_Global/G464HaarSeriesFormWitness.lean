import Rootless_Global.G463BinaryHaarSeries

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarSeriesSpectral_vanish {q n : TreeN} (p : FinPot q)
    (h : VanishFrom p.fn n) : VanishFrom (omegaHaarSpectralPot p).fn n := by
  intro w hw
  change omegaHaarWordRate q w * p.fn w = 𝟘
  rw [h w hw,mul_zero]

theorem omegaBinarySeriesLayer_weighted_cross (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (a : TreeN → QStar) (n : TreeN) (p : FinPot (TreeN.succ TreeN.one))
    (h : VanishFrom p.fn (TreeN.succ n)) :
    (omegaHaarWeightedForm _ hq).form p (omegaBinaryHaarSeriesLayer a n) = 𝟘 :=
  omegaCylinderLevelPot_cross_zero _ n p h (omegaBinaryHaarSeriesDetail a n)

theorem omegaBinarySeriesLayer_form_cross (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙)
    (a : TreeN → QStar) (n : TreeN) (p : FinPot (TreeN.succ TreeN.one))
    (h : VanishFrom p.fn (TreeN.succ n)) :
    (omegaHaarFormNorm _ hq hp).form p (omegaBinaryHaarSeriesLayer a n) = 𝟘 := by
  change omegaHaarWeightedPair p (omegaBinaryHaarSeriesLayer a n) +
    omegaHaarWeightedPair (omegaHaarSpectralPot p) (omegaBinaryHaarSeriesLayer a n) = 𝟘
  have h1 : omegaHaarWeightedPair p (omegaBinaryHaarSeriesLayer a n) = 𝟘 :=
    omegaCylinderLevelPot_cross_zero _ n p h (omegaBinaryHaarSeriesDetail a n)
  have h2 : omegaHaarWeightedPair (omegaHaarSpectralPot p) (omegaBinaryHaarSeriesLayer a n) = 𝟘 :=
    omegaCylinderLevelPot_cross_zero _ n (omegaHaarSpectralPot p) (omegaHaarSeriesSpectral_vanish p h)
      (omegaBinaryHaarSeriesDetail a n)
  rw [h1,h2,add_zero]

theorem omegaBinarySeries_sq_step (Q : PosForm (TreeN.succ TreeN.one)) (a : TreeN → QStar)
    (hcross : ∀ n p, VanishFrom p.fn (TreeN.succ n) → Q.form p (omegaBinaryHaarSeriesLayer a n) = 𝟘)
    (n : TreeN) : Q.sq (omegaBinaryHaarSeriesPot a (TreeN.succ n)) =
      Q.sq (omegaBinaryHaarSeriesPot a n) + Q.sq (omegaBinaryHaarSeriesLayer a n) := by
  rw [omegaBinaryHaarSeriesPot_step,Q.sq_add,hcross n _ (omegaBinaryHaarSeriesPot_vanish a n),add_zero,add_zero]

theorem omegaBinarySeries_nested_pair (Q : PosForm (TreeN.succ TreeN.one)) (a : TreeN → QStar)
    (hcross : ∀ n p, VanishFrom p.fn (TreeN.succ n) → Q.form p (omegaBinaryHaarSeriesLayer a n) = 𝟘)
    (i m : TreeN) : Q.form (omegaBinaryHaarSeriesPot a i) (omegaBinaryHaarSeriesPot a (m+i)) =
      Q.sq (omegaBinaryHaarSeriesPot a i) := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    cases c
    change Q.form (omegaBinaryHaarSeriesPot a i) (omegaBinaryHaarSeriesPot a (TreeN.succ (m+i))) = _
    rw [omegaBinaryHaarSeriesPot_step,Q.add_right,ih]
    have hi : TreeN.PathLE i (m+i) := by
      rw [TreeN.add_comm m i]
      exact TreeN.le_add i m
    rw [hcross (m+i) _ (vanishFrom_mono (omegaBinaryHaarSeriesPot_vanish a i) (succ_le_succ' hi)),add_zero]

theorem omegaBinarySeries_difference_sq (Q : PosForm (TreeN.succ TreeN.one)) (a : TreeN → QStar)
    (hcross : ∀ n p, VanishFrom p.fn (TreeN.succ n) → Q.form p (omegaBinaryHaarSeriesLayer a n) = 𝟘)
    (i m : TreeN) : Q.sq ((omegaBinaryHaarSeriesPot a i).sub (omegaBinaryHaarSeriesPot a (m+i))) =
      Q.sq (omegaBinaryHaarSeriesPot a (m+i)) + -Q.sq (omegaBinaryHaarSeriesPot a i) := by
  rw [Q.sq_sub,omegaBinarySeries_nested_pair Q a hcross i m,add_neg_cancel,zero_add,add_comm]

theorem omegaBinarySeries_tail_bound (Q : PosForm (TreeN.succ TreeN.one)) (a : TreeN → QStar)
    (hcross : ∀ n p, VanishFrom p.fn (TreeN.succ n) → Q.form p (omegaBinaryHaarSeriesLayer a n) = 𝟘)
    (C : QStar)
    (hstep : ∀ n, Q.sq (omegaBinaryHaarSeriesLayer a n) ≤ C * eps (TreeN.succ n))
    (i m : TreeN) : Q.sq (omegaBinaryHaarSeriesPot a (m+i)) + -Q.sq (omegaBinaryHaarSeriesPot a i) ≤
      C * (eps i + -eps (m+i)) := by
  induction m with
  | nil =>
    change Q.sq (omegaBinaryHaarSeriesPot a i) + -Q.sq (omegaBinaryHaarSeriesPot a i) ≤ C * (eps i + -eps i)
    rw [add_neg_cancel,add_neg_cancel,mul_zero]
    exact TOField.le_refl _
  | cons c m ih =>
    cases c
    change Q.sq (omegaBinaryHaarSeriesPot a (TreeN.succ (m+i))) + -Q.sq (omegaBinaryHaarSeriesPot a i) ≤
      C * (eps i + -eps (TreeN.succ (m+i)))
    rw [omegaBinarySeries_sq_step Q a hcross,add_right_comm (Q.sq (omegaBinaryHaarSeriesPot a (m+i)))
      (Q.sq (omegaBinaryHaarSeriesLayer a (m+i))) (-Q.sq (omegaBinaryHaarSeriesPot a i))]
    refine le_trans (add_le_add ih (hstep (m+i))) ?_
    apply le_of_eq
    rw [← left_distrib C (eps i + -eps (m+i)) (eps (TreeN.succ (m+i))),
      add_assoc (eps i) (-eps (m+i)) (eps (TreeN.succ (m+i)))]
    have he : -eps (K := QStar) (m+i) + eps (TreeN.succ (m+i)) = -eps (TreeN.succ (m+i)) := by
      rw [← eps_succ_add (m+i),neg_add,add_assoc,neg_add_cancel,add_zero]
    rw [he]

def omegaBinarySeriesMC (Q : PosForm (TreeN.succ TreeN.one)) (a : TreeN → QStar)
    (hcross : ∀ n p, VanishFrom p.fn (TreeN.succ n) → Q.form p (omegaBinaryHaarSeriesLayer a n) = 𝟘)
    (C : QStar) (hC : 𝟘 ≤ C)
    (hstep : ∀ n, Q.sq (omegaBinaryHaarSeriesLayer a n) ≤ C * eps (TreeN.succ n)) : MC Q where
  seq := omegaBinaryHaarSeriesPot a
  mod := omegaCylinderTraceModulus C
  cauchy := by
    intro k i j hi hj
    have aux : ∀ n m, TreeN.PathLE (omegaCylinderTraceModulus C k) n →
        Q.sq ((omegaBinaryHaarSeriesPot a n).sub (omegaBinaryHaarSeriesPot a (m+n))) ≤ eps k * eps k := by
      intro n m hn
      rw [omegaBinarySeries_difference_sq Q a hcross n m]
      refine le_trans (omegaBinarySeries_tail_bound Q a hcross C hstep n m) ?_
      refine le_trans (mul_le_mul_of_nonneg_left hC ?_) (omegaCylinderTraceModulus_bound C hC k n hn)
      have he := add_le_add_left (eps (K := QStar) n) (neg_le_neg (eps_nonneg (K := QStar) (m+n)))
      rw [neg_zero,add_zero] at he
      exact he
    cases TreeN.le_or_lt i j with
    | inl hij =>
      obtain ⟨m,hm⟩ := TreeN.exists_of_le hij
      subst j
      rw [TreeN.add_comm i m]
      exact aux i m hi
    | inr hji =>
      obtain ⟨m,hm⟩ := TreeN.exists_of_le (TreeN.le_of_lt hji)
      subst i
      rw [TreeN.add_comm j m,Q.sq_sub_comm]
      exact aux j m hj

theorem omegaBinaryHaarRate_exact (n : TreeN) :
    omegaHaarEnergyRate (TreeN.succ TreeN.one) n = natCast (K := QStar) (twoPow n) := by
  have h : (natCast (TreeN.succ TreeN.one) : QStar) + -𝟙 = 𝟙 := by
    change (𝟙 + natCast TreeN.one : QStar) + -𝟙 = 𝟙
    rw [natCast_one]
    exact add_sub_cancel_right _ _
  unfold omegaHaarEnergyRate
  rw [h,one_mul,omegaBinaryCylinderLevelCount]

def omegaBinaryFormSeriesMC (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) : MC (omegaHaarFormNorm _ hq hp) := by
  let C : QStar := (𝟙 + 𝟙) + (𝟙 + 𝟙)
  have h2 : (𝟘 : QStar) ≤ 𝟙 + 𝟙 := by
    have he := add_le_add (zero_le_one (K := QStar)) (zero_le_one (K := QStar))
    rw [add_zero] at he
    exact he
  have hC : 𝟘 ≤ C := by
    have he := add_le_add h2 h2
    rw [add_zero] at he
    exact he
  apply omegaBinarySeriesMC (omegaHaarFormNorm _ hq hp) (fun n => eps n)
    (omegaBinarySeriesLayer_form_cross hq hp _) C hC
  intro n
  rw [omegaBinaryHaarSeriesLayer_form hq hp,omegaBinaryHaarRate_exact,← mul_assoc,natCast_twoPow_mul_eps,one_mul]
  have h := mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) n) (eps_le_one (K := QStar) n)
  rw [mul_one] at h
  refine le_trans (add_le_add_right _ h) ?_
  apply le_of_eq
  change eps n + eps n = ((𝟙 + 𝟙) + (𝟙 + 𝟙)) * eps (TreeN.succ n)
  have he : (𝟙 + 𝟙 : QStar) * eps (TreeN.succ n) = eps n := by
    rw [right_distrib (𝟙 : QStar) 𝟙 (eps (TreeN.succ n)),one_mul,eps_succ_add]
  rw [right_distrib (𝟙+𝟙) (𝟙+𝟙) (eps (TreeN.succ n)),he]

end Rootless
end LocalStar
