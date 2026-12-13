import Rootless_Global.G453HaarResolvent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarResolventImageFactor (q n : TreeN) : QStar :=
  omegaHaarDepthRate q n * omegaHaarResolventFactor q n

theorem omegaHaarResolventFactor_partition (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (n : TreeN) :
    omegaHaarResolventFactor q n + omegaHaarResolventImageFactor q n = 𝟙 := by
  unfold omegaHaarResolventImageFactor omegaHaarResolventFactor
  let d := omegaHaarDepthRate q n
  change inv (𝟙+d) + d*inv (𝟙+d) = 𝟙
  have he : inv (𝟙+d) + d*inv (𝟙+d) = (𝟙+d)*inv (𝟙+d) := by rw [right_distrib,one_mul]
  exact he.trans (LocalStar.mul_inv_self (ne_zero_of_pos (omegaHaarResolventDen_pos q hq hp n)))

theorem omegaHaarResolventImageFactor_nonneg (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (n : TreeN) : 𝟘 ≤ omegaHaarResolventImageFactor q n :=
  mul_nonneg (omegaHaarDepthRate_nonneg q hq hp n) (omegaHaarResolventFactor_nonneg q hq hp n)

theorem omegaHaarResolventImageFactor_le_one (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (n : TreeN) : omegaHaarResolventImageFactor q n ≤ 𝟙 := by
  have h := le_add_of_nonneg_right (x := omegaHaarResolventImageFactor q n) (omegaHaarResolventFactor_nonneg q hq hp n)
  rw [add_comm (omegaHaarResolventImageFactor q n) (omegaHaarResolventFactor q n),
    omegaHaarResolventFactor_partition q hq hp n] at h
  exact h

theorem omegaHaarResolventImageFactor_sq_le (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (n : TreeN) :
    omegaHaarResolventImageFactor q n * omegaHaarResolventImageFactor q n ≤ 𝟙 := by
  have h := mul_le_mul_of_nonneg_left (omegaHaarResolventImageFactor_nonneg q hq hp n)
    (omegaHaarResolventImageFactor_le_one q hq hp n)
  rw [mul_one] at h
  exact le_trans h (omegaHaarResolventImageFactor_le_one q hq hp n)

def omegaHaarResolventImage {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : OmegaHaarCompletion q hq → OmegaHaarCompletion q hq :=
  omegaHaarCompletedMultiplier hq (omegaHaarResolventImageFactor q) (omegaHaarResolventImageFactor_sq_le q hq hp)

theorem omegaHaarResolventImage_finite {q : TreeN} (p : FinPot q) :
    FinPot.Eqv (omegaHaarSpectralPot (omegaHaarLevelMultiplier (omegaHaarResolventFactor q) p))
      (omegaHaarLevelMultiplier (omegaHaarResolventImageFactor q) p) := by
  intro w
  change omegaHaarWordRate q w * (omegaHaarResolventFactor q (Word.depth w) * p.fn w) =
    (omegaHaarDepthRate q (Word.depth w) * omegaHaarResolventFactor q (Word.depth w)) * p.fn w
  rw [omegaHaarDepthRate_word q w, mul_assoc]

def OmegaHaarTrackedOperatorGraph {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) : Prop :=
  ∃ X Y : MC (omegaHaarWeightedForm q hq), cls X = x ∧ cls Y = y ∧
    (∀ n, OmegaHaarFiniteBalanced (X.seq n)) ∧ (∀ n, OmegaHaarFiniteBalanced (Y.seq n)) ∧
    ∀ n, FinPot.Eqv (omegaHaarSpectralPot (X.seq n)) (Y.seq n)

theorem omegaHaarTrackedGraph_finite {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (p : FinPot q) (hp : OmegaHaarFiniteBalanced p) :
    OmegaHaarTrackedOperatorGraph hq (Energy.embed (omegaHaarWeightedForm q hq) p)
      (Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p)) :=
  ⟨MC.const _ p, MC.const _ (omegaHaarSpectralPot p), rfl, rfl,
    fun _ => hp, fun _ => omegaHaarSpectralPot_balanced p hp, fun _ => FinPot.Eqv.refl _⟩

theorem omegaHaarTrackedGraph_resolvent {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (t : OmegaHaarCompletion q hq)
    (ht : OmegaHaarTrackedBoundary q hq t) :
    OmegaHaarTrackedOperatorGraph hq (omegaHaarResolvent hq hp t) (omegaHaarResolventImage hq hp t) := by
  obtain ⟨T,hT,hB⟩ := (omegaHaarTrackedBoundary_iff_balanced q hq t).mp ht
  refine ⟨omegaHaarLevelMultiplierMC hq (omegaHaarResolventFactor q) (omegaHaarResolventFactor_sq_le q hq hp) T,
    omegaHaarLevelMultiplierMC hq (omegaHaarResolventImageFactor q) (omegaHaarResolventImageFactor_sq_le q hq hp) T,
    ?_,?_,fun n => omegaHaarLevelMultiplier_balanced _ _ (hB n),
    fun n => omegaHaarLevelMultiplier_balanced _ _ (hB n),fun n => omegaHaarResolventImage_finite (T.seq n)⟩
  · rw [← hT]
    rfl
  · rw [← hT]
    rfl

theorem omegaHaarTrackedGraph_pair_test {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) (h : OmegaHaarTrackedOperatorGraph hq x y) (p : FinPot q) :
    cpair y (Energy.embed (omegaHaarWeightedForm q hq) p) =
      cpair x (Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p)) := by
  obtain ⟨X,Y,hX,hY,_,_,he⟩ := h
  rw [← hX,← hY]
  apply TreeR.mkR_sound
  apply TOField.seqEquiv_of_eq
  intro n
  change omegaHaarWeightedPair (Y.seq n) p = omegaHaarWeightedPair (X.seq n) (omegaHaarSpectralPot p)
  exact (omegaHaarWeightedPair_congr (he n).symm (FinPot.Eqv.refl p)).trans (omegaHaarSpectralPot_symmetric (X.seq n) p)

theorem omegaHaarTrackedGraph_single_valued {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y z : OmegaHaarCompletion q hq) (hy : OmegaHaarTrackedOperatorGraph hq x y)
    (hz : OmegaHaarTrackedOperatorGraph hq x z) : y = z := by
  apply omegaCompletionFiniteTests_separate (omegaHaarWeightedForm q hq) y z
  intro p
  exact (omegaHaarTrackedGraph_pair_test hq x y hy p).trans (omegaHaarTrackedGraph_pair_test hq x z hz p).symm

theorem omegaHaarTrackedGraph_resolvent_eq {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (h : OmegaHaarTrackedOperatorGraph hq x y) : omegaHaarResolvent hq hp (Comp.add x y) = x := by
  obtain ⟨X,Y,hX,hY,_,_,he⟩ := h
  rw [← hX,← hY, Comp.add_cls]
  apply (cls_eq_iff _ _).mpr
  intro k
  refine ⟨TreeN.zero,fun n _ => ?_⟩
  let P := omegaHaarWeightedForm q hq
  let T := omegaHaarLevelMultiplier (omegaHaarResolventFactor q) ((X.seq n).add (Y.seq n))
  change P.sq (T.sub (X.seq n)) ≤ _
  have hT : FinPot.Eqv T (X.seq n) := by
    refine FinPot.Eqv.trans (v := omegaHaarLevelMultiplier (omegaHaarResolventFactor q) ((X.seq n).add (omegaHaarSpectralPot (X.seq n)))) ?_ ?_
    · apply omegaHaarLevelMultiplier_congr
      intro w
      change (X.seq n).fn w + (Y.seq n).fn w = (X.seq n).fn w + (omegaHaarSpectralPot (X.seq n)).fn w
      rw [he n w]
    · exact omegaHaarResolvent_finite_inverse hq hp (X.seq n)
  have hS : FinPot.Eqv (T.sub (X.seq n)) ((X.seq n).sub (X.seq n)) := by
    intro w
    change T.fn w + -(X.seq n).fn w = (X.seq n).fn w + -(X.seq n).fn w
    rw [hT w]
  rw [P.sq_congr hS, P.sq_sub_self]
  exact epsq_nonneg k

theorem omegaHaarTrackedGraph_domain_iff_range {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : OmegaHaarCompletion q hq) :
    (∃ y, OmegaHaarTrackedOperatorGraph hq x y) ↔
      ∃ t, OmegaHaarTrackedBoundary q hq t ∧ omegaHaarResolvent hq hp t = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h
    have he := omegaHaarTrackedGraph_resolvent_eq hq hp x y hy
    obtain ⟨X,Y,hX,hY,hBX,hBY,_⟩ := hy
    have hx := (omegaHaarTrackedBoundary_iff_balanced q hq x).mpr ⟨X,hX,hBX⟩
    have hyB := (omegaHaarTrackedBoundary_iff_balanced q hq y).mpr ⟨Y,hY,hBY⟩
    exact ⟨Comp.add x y, omegaHaarTrackedBoundary_add q hq x y hx hyB,he⟩
  · intro h
    obtain ⟨t,ht,he⟩ := h
    refine ⟨omegaHaarResolventImage hq hp t,?_⟩
    rw [← he]
    exact omegaHaarTrackedGraph_resolvent hq hp t ht

end Rootless
end LocalStar
