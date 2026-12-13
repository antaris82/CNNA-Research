import Rootless_Global.G459HaarGraphWeakCharacterization

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy
open TreeN (PathLE succ maxN)

theorem omegaHaarFiniteBalanced_neg {q : TreeN} (p : FinPot q) (h : OmegaHaarFiniteBalanced p) :
    OmegaHaarFiniteBalanced p.neg := by
  intro n
  funext u
  have hz := (congrFun (omegaCylinderLevelMean_restrict q n p.fn) u).symm.trans (congrFun (h n) u)
  change omegaCylinderMean q p.fn u.val = 𝟘 at hz
  refine (congrFun (omegaCylinderLevelMean_restrict q n p.neg.fn) u).trans ?_
  change omegaCylinderMean q p.neg.fn u.val = 𝟘
  unfold omegaCylinderMean
  have he : FinSum.sumC q (fun c => p.neg.fn (c::u.val)) = -FinSum.sumC q (fun c => p.fn (c::u.val)) :=
    FinSum.sumC_neg q (fun c => p.fn (c::u.val))
  rw [he,mul_neg]
  change -(omegaCylinderMean q p.fn u.val) = 𝟘
  rw [hz,neg_zero]

theorem omegaCompletion_own_tests_separate {q : TreeN} {Q : PosForm q} (W : MC Q)
    (h : ∀ n, cpair (cls W) (Energy.embed Q (W.seq n)) = 𝟘) : cnorm2 (cls W) = 𝟘 := by
  show TreeR.mkR (MC.pairCSeq W W) = TreeR.mkR (constSeq 𝟘)
  refine TreeR.mkR_sound fun k => ?_
  refine ⟨maxN (W.mod TreeN.zero) (W.mod (W.bnd + succ k)),fun n hn => ?_⟩
  have hn0 := TreeN.le_of_maxN_le_left hn
  have hn1 := TreeN.le_of_maxN_le_right hn
  have hv := TreeR.mkR_exact (a := MC.pairCSeq W (MC.const Q (W.seq n))) (b := constSeq 𝟘) (h n)
  obtain ⟨M,hM⟩ := hv (succ k)
  let m := maxN M (W.mod (W.bnd + succ k))
  have hm1 : PathLE M m := TreeN.le_maxN_left _ _
  have hm2 : PathLE (W.mod (W.bnd + succ k)) m := TreeN.le_maxN_right _ _
  have h1 : abs (Q.form (W.seq m) (W.seq n)) ≤ eps (succ k) := by
    have hh := hM m hm1
    change abs (Q.form (W.seq m) (W.seq n) + -𝟘) ≤ _ at hh
    rw [neg_zero,add_zero] at hh
    exact hh
  have h2 : abs (Q.form ((W.seq n).sub (W.seq m)) (W.seq n)) ≤ eps (succ k) :=
    Q.form_small (W.cauchy _ n m hn1 hm2) (MC.sq_le_twoPow_mono hn0 (TreeN.le_refl _))
  have e : Q.sq (W.seq n) = Q.form ((W.seq n).sub (W.seq m)) (W.seq n) + Q.form (W.seq m) (W.seq n) := by
    rw [Q.sub_left,add_assoc,neg_add_cancel,add_zero] <;> rfl
  show abs (Q.sq (W.seq n) + -𝟘) ≤ eps k
  rw [neg_zero,add_zero,e,← eps_succ_add k]
  exact le_trans (abs_add _ _) (add_le_add h2 h1)

theorem omegaHaarBalancedTests_separate {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) (hx : OmegaHaarTrackedBoundary q hq x) (hy : OmegaHaarTrackedBoundary q hq y)
    (h : ∀ p : FinPot q, OmegaHaarFiniteBalanced p →
      cpair x (Energy.embed (omegaHaarWeightedForm q hq) p) = cpair y (Energy.embed (omegaHaarWeightedForm q hq) p)) : x = y := by
  obtain ⟨X,hX,hBX⟩ := (omegaHaarTrackedBoundary_iff_balanced q hq x).mp hx
  obtain ⟨Y,hY,hBY⟩ := (omegaHaarTrackedBoundary_iff_balanced q hq y).mp hy
  let Q := omegaHaarWeightedForm q hq
  have hW : ∀ n, OmegaHaarFiniteBalanced ((MC.sub X Y).seq n) := fun n =>
    omegaHaarFiniteBalanced_add (X.seq n) (Y.seq n).neg (hBX n) (omegaHaarFiniteBalanced_neg (Y.seq n) (hBY n))
  have hz : cnorm2 (cls (MC.sub X Y)) = 𝟘 := by
    apply omegaCompletion_own_tests_separate
    intro n
    let p := (MC.sub X Y).seq n
    have he := h p (hW n)
    rw [← hX,← hY] at he
    change cpair (cls (MC.sub X Y)) (Energy.embed Q p) = 𝟘
    rw [← Comp.sub_cls]
    unfold Comp.sub
    rw [cpair_add_left,cpair_neg_left,he,add_neg_cancel]
  rw [← hX,← hY]
  apply Energy.eq_of_cdist2_eq_zero
  exact hz

theorem omegaHaarWeakGraph_balanced_shift {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) (p : FinPot q)
    (h : cpair y (Energy.embed (omegaHaarWeightedForm q hq) p) =
      cpair x (Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p))) :
    cpair x (Energy.embed (omegaHaarWeightedForm q hq) (p.add (omegaHaarSpectralPot p))) =
      cpair (Comp.add x y) (Energy.embed (omegaHaarWeightedForm q hq) p) := by
  refine (omegaCompletion_pair_embed_add (omegaHaarWeightedForm q hq) x p (omegaHaarSpectralPot p)).trans ?_
  rw [← h]
  exact (cpair_add_left x y (Energy.embed (omegaHaarWeightedForm q hq) p)).symm

theorem omegaHaarTrackedGraph_iff_balanced_tests {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (hx : OmegaHaarTrackedBoundary q hq x) (hy : OmegaHaarTrackedBoundary q hq y) :
    OmegaHaarTrackedOperatorGraph hq x y ↔ ∀ p : FinPot q, OmegaHaarFiniteBalanced p →
      cpair y (Energy.embed (omegaHaarWeightedForm q hq) p) =
        cpair x (Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p)) := by
  constructor
  · intro h p _
    exact omegaHaarTrackedGraph_pair_test hq x y h p
  · intro h
    let Q := omegaHaarWeightedForm q hq
    let t := Comp.add x y
    let u := omegaHaarResolvent hq hp t
    let v := omegaHaarResolventImage hq hp t
    have ht := omegaHaarTrackedBoundary_add q hq x y hx hy
    have hu : OmegaHaarTrackedBoundary q hq u := omegaHaarResolvent_balanced hq hp t ht
    have hg := omegaHaarTrackedGraph_resolvent hq hp t ht
    have hsum : Comp.add u v = t := omegaHaarResolvent_completed_partition hq hp t
    apply (omegaHaarTrackedGraph_resolvent_iff hq hp x y hx hy).mpr
    change u = x
    apply omegaHaarBalancedTests_separate hq u x hu hx
    intro p hb
    let a := omegaHaarLevelMultiplier (omegaHaarResolventFactor q) p
    have haB : OmegaHaarFiniteBalanced a := omegaHaarLevelMultiplier_balanced _ p hb
    have ha : Energy.embed Q (a.add (omegaHaarSpectralPot a)) = Energy.embed Q p :=
      (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr (omegaHaarResolvent_inverse_finite hq hp p)
    have e1 := omegaHaarWeakGraph_balanced_shift hq x y a (h a haB)
    have e2 := omegaHaarWeakGraph_shift_test hq u v (omegaHaarTrackedGraph_pair_test hq u v hg) a
    change cpair x (Energy.embed Q (a.add (omegaHaarSpectralPot a))) = cpair t (Energy.embed Q a) at e1
    change cpair u (Energy.embed Q (a.add (omegaHaarSpectralPot a))) = cpair (Comp.add u v) (Energy.embed Q a) at e2
    rw [ha] at e1
    rw [ha,hsum] at e2
    exact e2.trans e1.symm

theorem omegaHaarTrackedGraph_iff_relative_adjoint {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (hx : OmegaHaarTrackedBoundary q hq x) (hy : OmegaHaarTrackedBoundary q hq y) :
    OmegaHaarTrackedOperatorGraph hq x y ↔ ∀ u v : OmegaHaarCompletion q hq,
      OmegaHaarTrackedOperatorGraph hq u v → cpair y u = cpair x v := by
  constructor
  · intro hxy u v huv
    exact omegaHaarTrackedGraph_symmetric hq x y u v hxy huv
  · intro h
    apply (omegaHaarTrackedGraph_iff_balanced_tests hq hp x y hx hy).mpr
    intro p hb
    exact h _ _ (omegaHaarTrackedGraph_finite hq p hb)

end Rootless
end LocalStar
