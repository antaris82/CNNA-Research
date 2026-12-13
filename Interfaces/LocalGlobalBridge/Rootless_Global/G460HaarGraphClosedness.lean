import Rootless_Global.G459HaarGraphWeakCharacterization

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarCompletedMultiplier_distance_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) (x y : OmegaHaarCompletion q hq) :
    cdist2 (omegaHaarCompletedMultiplier hq s hs x) (omegaHaarCompletedMultiplier hq s hs y) ≤ cdist2 x y := by
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      let Q := omegaHaarWeightedForm q hq
      change TreeR.mkR (MC.pairCSeq (MC.sub (omegaHaarLevelMultiplierMC hq s hs X)
        (omegaHaarLevelMultiplierMC hq s hs Y)) (MC.sub (omegaHaarLevelMultiplierMC hq s hs X)
        (omegaHaarLevelMultiplierMC hq s hs Y))) ≤ TreeR.mkR (MC.pairCSeq (MC.sub X Y) (MC.sub X Y))
      apply Energy.mkR_le_mkR TreeN.zero
      intro n _
      change Q.sq ((omegaHaarLevelMultiplier s (X.seq n)).sub (omegaHaarLevelMultiplier s (Y.seq n))) ≤ Q.sq ((X.seq n).sub (Y.seq n))
      rw [Q.sq_congr (omegaHaarLevelMultiplier_sub s (X.seq n) (Y.seq n)).symm]
      exact omegaHaarLevelMultiplier_sq_le hq s hs ((X.seq n).sub (Y.seq n))

theorem omegaHaarCompletedMultiplier_converges {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) (f : TreeN → OmegaHaarCompletion q hq)
    (x : OmegaHaarCompletion q hq) (h : CompConvergesTo f x) :
    CompConvergesTo (fun n => omegaHaarCompletedMultiplier hq s hs (f n)) (omegaHaarCompletedMultiplier hq s hs x) := by
  intro k
  obtain ⟨N,hN⟩ := h k
  exact ⟨N,fun n hn => TreeR.le_trans (omegaHaarCompletedMultiplier_distance_le hq s hs (f n) x) (hN n hn)⟩

theorem omegaHaarResolvent_converges {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (f : TreeN → OmegaHaarCompletion q hq)
    (x : OmegaHaarCompletion q hq) (h : CompConvergesTo f x) :
    CompConvergesTo (fun n => omegaHaarResolvent hq hp (f n)) (omegaHaarResolvent hq hp x) :=
  omegaHaarCompletedMultiplier_converges hq _ _ f x h

theorem omegaCompletion_add_distance_eps {q : TreeN} {Q : PosForm q} (x y u v : Comp Q) (k : TreeN)
    (hx : cdist2 x u ≤ TreeR.ofQ (eps (TreeN.succ k)*eps (TreeN.succ k)))
    (hy : cdist2 y v ≤ TreeR.ofQ (eps (TreeN.succ k)*eps (TreeN.succ k))) :
    cdist2 (Comp.add x y) (Comp.add u v) ≤ TreeR.ofQ (eps k*eps k) := by
  revert hx hy
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      induction u using Quotient.ind with
      | _ U =>
        induction v using Quotient.ind with
        | _ V =>
          intro hx hy
          apply TreeR.le_of_forall_le_add_eps
          intro j
          rw [← TreeR.ofQ_add]
          obtain ⟨N1,hN1⟩ := Energy.eventually_le_of_mkR_le hx (TreeN.succ (TreeN.succ j))
          obtain ⟨N2,hN2⟩ := Energy.eventually_le_of_mkR_le hy (TreeN.succ (TreeN.succ j))
          apply Energy.mkR_le_ofQ (TreeN.maxN N1 N2)
          intro n hn
          change Q.sq (((X.seq n).add (Y.seq n)).sub ((U.seq n).add (V.seq n))) ≤ _
          rw [Q.sq_congr (MC.add_sub_add_eqv (X.seq n) (Y.seq n) (U.seq n) (V.seq n))]
          apply le_trans (Q.sq_add_le _ _)
          have h1 := hN1 n (TreeN.le_of_maxN_le_left hn)
          have h2 := hN2 n (TreeN.le_of_maxN_le_right hn)
          change Q.sq ((X.seq n).sub (U.seq n)) ≤ _ at h1
          change Q.sq ((Y.seq n).sub (V.seq n)) ≤ _ at h2
          refine le_trans (add_le_add (mul_le_mul_of_nonneg_left two_nonneg_q h1) (mul_le_mul_of_nonneg_left two_nonneg_q h2)) ?_
          rw [Energy.two_slack,Energy.four_eps]
          exact add_le_add_right (eps j) (Energy.two_epsq_le k)

theorem omegaCompletion_add_converges {q : TreeN} {Q : PosForm q} (f g : TreeN → Comp Q) (x y : Comp Q)
    (hf : CompConvergesTo f x) (hg : CompConvergesTo g y) :
    CompConvergesTo (fun n => Comp.add (f n) (g n)) (Comp.add x y) := by
  intro k
  obtain ⟨N1,hN1⟩ := hf (TreeN.succ k)
  obtain ⟨N2,hN2⟩ := hg (TreeN.succ k)
  refine ⟨TreeN.maxN N1 N2,fun n hn => ?_⟩
  exact omegaCompletion_add_distance_eps (f n) (g n) x y k
    (hN1 n (TreeN.le_of_maxN_le_left hn)) (hN2 n (TreeN.le_of_maxN_le_right hn))

theorem omegaHaarTrackedGraph_closed_relative {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (f g : TreeN → OmegaHaarCompletion q hq)
    (x y : OmegaHaarCompletion q hq) (h : ∀ n, OmegaHaarTrackedOperatorGraph hq (f n) (g n))
    (hf : CompConvergesTo f x) (hg : CompConvergesTo g y)
    (hx : OmegaHaarTrackedBoundary q hq x) (hy : OmegaHaarTrackedBoundary q hq y) :
    OmegaHaarTrackedOperatorGraph hq x y := by
  have ha := omegaCompletion_add_converges f g x y hf hg
  have hr := omegaHaarResolvent_converges hq hp (fun n => Comp.add (f n) (g n)) (Comp.add x y) ha
  have ht : CompConvergesTo f (omegaHaarResolvent hq hp (Comp.add x y)) := by
    intro k
    obtain ⟨N,hN⟩ := hr k
    refine ⟨N,fun n hn => ?_⟩
    have he := hN n hn
    change cdist2 (omegaHaarResolvent hq hp (Comp.add (f n) (g n)))
      (omegaHaarResolvent hq hp (Comp.add x y)) ≤ _ at he
    rw [omegaHaarTrackedGraph_resolvent_eq hq hp (f n) (g n) (h n)] at he
    exact he
  exact (omegaHaarTrackedGraph_resolvent_iff hq hp x y hx hy).mpr (Energy.comp_limit_unique ht hf)

theorem omegaHaarTrackedGraph_domain_dense {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x : OmegaHaarCompletion q hq) (hx : OmegaHaarTrackedBoundary q hq x) (k : TreeN) :
    ∃ u v : OmegaHaarCompletion q hq, OmegaHaarTrackedOperatorGraph hq u v ∧
      cdist2 x u ≤ TreeR.ofQ (eps k*eps k) := by
  obtain ⟨X,hX,hB⟩ := (omegaHaarTrackedBoundary_iff_balanced q hq x).mp hx
  let n := X.mod k
  let p := X.seq n
  refine ⟨Energy.embed (omegaHaarWeightedForm q hq) p,
    Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p),
    omegaHaarTrackedGraph_finite hq p (hB n),?_⟩
  rw [← hX]
  exact Energy.density X k n (TreeN.le_refl _)

end Rootless
end LocalStar
