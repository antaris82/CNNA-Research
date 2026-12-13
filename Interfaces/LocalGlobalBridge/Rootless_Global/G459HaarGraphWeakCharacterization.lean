import Rootless_Global.G458HaarGraphFormInclusion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaCompletion_cls_eq_of_pointwise_eqv {q : TreeN} {Q : PosForm q} (X Y : MC Q)
    (h : ∀ n, FinPot.Eqv (X.seq n) (Y.seq n)) : cls X = cls Y := by
  apply (cls_eq_iff X Y).mpr
  intro k
  refine ⟨TreeN.zero,fun n _ => ?_⟩
  have he : FinPot.Eqv ((X.seq n).sub (Y.seq n)) ((Y.seq n).sub (Y.seq n)) := by
    intro w
    exact congrArg (fun a : QStar => a + -(Y.seq n).fn w) (h n w)
  change Q.sq ((X.seq n).sub (Y.seq n)) ≤ eps k * eps k
  rw [Q.sq_congr he,Q.sq_sub_self]
  exact epsq_nonneg k

theorem omegaCompletion_pair_embed_add {q : TreeN} (Q : PosForm q) (x : Comp Q) (p r : FinPot q) :
    cpair x (Energy.embed Q (p.add r)) = cpair x (Energy.embed Q p) + cpair x (Energy.embed Q r) := by
  have he : Energy.embed Q (p.add r) = Comp.add (Energy.embed Q p) (Energy.embed Q r) :=
    cls_eq_of_seq (fun _ => rfl)
  calc
    _ = cpair x (Comp.add (Energy.embed Q p) (Energy.embed Q r)) := congrArg (cpair x) he
    _ = cpair (Comp.add (Energy.embed Q p) (Energy.embed Q r)) x := cpair_comm _ _
    _ = cpair (Energy.embed Q p) x + cpair (Energy.embed Q r) x := cpair_add_left _ _ _
    _ = _ := by rw [cpair_comm (Energy.embed Q p) x,cpair_comm (Energy.embed Q r) x]

theorem omegaCompletion_add_left_cancel {q : TreeN} (Q : PosForm q) (x y z : Comp Q)
    (h : Comp.add x y = Comp.add x z) : y = z := by
  apply omegaCompletionFiniteTests_separate Q y z
  intro p
  have he := congrArg (fun v : Comp Q => cpair v (Energy.embed Q p)) h
  have hy := cpair_add_left x y (Energy.embed Q p)
  have hz := cpair_add_left x z (Energy.embed Q p)
  have hsum := hy.symm.trans (he.trans hz)
  exact CRing.add_left_cancel hsum

theorem omegaHaarResolvent_completed_partition {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (t : OmegaHaarCompletion q hq) :
    Comp.add (omegaHaarResolvent hq hp t) (omegaHaarResolventImage hq hp t) = t := by
  induction t using Quotient.ind with
  | _ T =>
    change cls (MC.add (omegaHaarLevelMultiplierMC hq (omegaHaarResolventFactor q)
      (omegaHaarResolventFactor_sq_le q hq hp) T) (omegaHaarLevelMultiplierMC hq
        (omegaHaarResolventImageFactor q) (omegaHaarResolventImageFactor_sq_le q hq hp) T)) = cls T
    apply omegaCompletion_cls_eq_of_pointwise_eqv
    intro n w
    change omegaHaarResolventFactor q (Word.depth w)*(T.seq n).fn w +
      omegaHaarResolventImageFactor q (Word.depth w)*(T.seq n).fn w = (T.seq n).fn w
    rw [← right_distrib,omegaHaarResolventFactor_partition q hq hp,one_mul]

theorem omegaHaarTrackedGraph_resolvent_iff {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (hx : OmegaHaarTrackedBoundary q hq x) (hy : OmegaHaarTrackedBoundary q hq y) :
    OmegaHaarTrackedOperatorGraph hq x y ↔ omegaHaarResolvent hq hp (Comp.add x y) = x := by
  constructor
  · exact omegaHaarTrackedGraph_resolvent_eq hq hp x y
  · intro he
    let t := Comp.add x y
    have ht := omegaHaarTrackedBoundary_add q hq x y hx hy
    have hg := omegaHaarTrackedGraph_resolvent hq hp t ht
    have hsum := omegaHaarResolvent_completed_partition hq hp t
    change omegaHaarResolvent hq hp t = x at he
    change OmegaHaarTrackedOperatorGraph hq (omegaHaarResolvent hq hp t) (omegaHaarResolventImage hq hp t) at hg
    change Comp.add (omegaHaarResolvent hq hp t) (omegaHaarResolventImage hq hp t) = t at hsum
    rw [he] at hg hsum
    have hei : omegaHaarResolventImage hq hp t = y :=
      omegaCompletion_add_left_cancel (omegaHaarWeightedForm q hq) x _ y hsum
    rw [hei] at hg
    exact hg

theorem omegaHaarWeakGraph_shift_test {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq)
    (h : ∀ p : FinPot q, cpair y (Energy.embed (omegaHaarWeightedForm q hq) p) =
      cpair x (Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p))) (p : FinPot q) :
    cpair x (Energy.embed (omegaHaarWeightedForm q hq) (p.add (omegaHaarSpectralPot p))) =
      cpair (Comp.add x y) (Energy.embed (omegaHaarWeightedForm q hq) p) := by
  refine (omegaCompletion_pair_embed_add (omegaHaarWeightedForm q hq) x p (omegaHaarSpectralPot p)).trans ?_
  rw [← h p]
  exact (cpair_add_left x y (Energy.embed (omegaHaarWeightedForm q hq) p)).symm

theorem omegaHaarTrackedGraph_iff_finite_tests {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (hx : OmegaHaarTrackedBoundary q hq x) (hy : OmegaHaarTrackedBoundary q hq y) :
    OmegaHaarTrackedOperatorGraph hq x y ↔
      ∀ p : FinPot q, cpair y (Energy.embed (omegaHaarWeightedForm q hq) p) =
        cpair x (Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p)) := by
  constructor
  · exact omegaHaarTrackedGraph_pair_test hq x y
  · intro h
    let Q := omegaHaarWeightedForm q hq
    let t := Comp.add x y
    let u := omegaHaarResolvent hq hp t
    let v := omegaHaarResolventImage hq hp t
    have ht := omegaHaarTrackedBoundary_add q hq x y hx hy
    have hg := omegaHaarTrackedGraph_resolvent hq hp t ht
    have hsum : Comp.add u v = t := omegaHaarResolvent_completed_partition hq hp t
    have hxu : x = u := by
      apply omegaCompletionFiniteTests_separate Q x u
      intro p
      let a := omegaHaarLevelMultiplier (omegaHaarResolventFactor q) p
      have ha : Energy.embed Q (a.add (omegaHaarSpectralPot a)) = Energy.embed Q p :=
        (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr
          (omegaHaarResolvent_inverse_finite hq hp p)
      have e1 := omegaHaarWeakGraph_shift_test hq x y h a
      have e2 := omegaHaarWeakGraph_shift_test hq u v (omegaHaarTrackedGraph_pair_test hq u v hg) a
      change cpair x (Energy.embed Q (a.add (omegaHaarSpectralPot a))) =
        cpair t (Energy.embed Q a) at e1
      change cpair u (Energy.embed Q (a.add (omegaHaarSpectralPot a))) =
        cpair (Comp.add u v) (Energy.embed Q a) at e2
      rw [ha] at e1
      rw [ha,hsum] at e2
      exact e1.trans e2.symm
    have hyv : y = v := by
      apply omegaCompletion_add_left_cancel Q x y v
      exact hsum.symm.trans (congrArg (fun z => Comp.add z v) hxu).symm
    change OmegaHaarTrackedOperatorGraph hq u v at hg
    rw [← hxu,← hyv] at hg
    exact hg

theorem omegaHaarTrackedGraph_symmetric {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y u v : OmegaHaarCompletion q hq) (hxy : OmegaHaarTrackedOperatorGraph hq x y)
    (huv : OmegaHaarTrackedOperatorGraph hq u v) : cpair y u = cpair x v := by
  obtain ⟨X,Y,hX,hY,_,_,he⟩ := hxy
  obtain ⟨U,V,hU,hV,_,_,hf⟩ := huv
  rw [← hX,← hY,← hU,← hV]
  apply TreeR.mkR_sound
  apply TOField.seqEquiv_of_eq
  intro n
  change omegaHaarWeightedPair (Y.seq n) (U.seq n) = omegaHaarWeightedPair (X.seq n) (V.seq n)
  exact (omegaHaarWeightedPair_congr (he n).symm (FinPot.Eqv.refl _)).trans
    ((omegaHaarSpectralPot_symmetric (X.seq n) (U.seq n)).trans
      (omegaHaarWeightedPair_congr (FinPot.Eqv.refl _) (hf n)))

theorem omegaHaarTrackedGraph_nonneg {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (h : OmegaHaarTrackedOperatorGraph hq x y) : (𝟘 : TreeRStar) ≤ cpair y x := by
  obtain ⟨X,Y,hX,hY,_,_,he⟩ := h
  rw [← hX,← hY]
  change TreeR.mkR (constSeq (𝟘 : QStar)) ≤ TreeR.mkR (MC.pairCSeq Y X)
  apply Energy.mkR_le_mkR TreeN.zero
  intro n _
  change (𝟘 : QStar) ≤ omegaHaarWeightedPair (Y.seq n) (X.seq n)
  rw [omegaHaarWeightedPair_congr (he n).symm (FinPot.Eqv.refl _)]
  exact omegaHaarFiniteEnergyPair_nonneg hq hp (X.seq n)

end Rootless
end LocalStar
