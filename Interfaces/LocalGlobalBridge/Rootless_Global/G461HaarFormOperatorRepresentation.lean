import Rootless_Global.G460HaarGraphClosedness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarGraphFormMC {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (X Y : MC (omegaHaarWeightedForm q hq))
    (he : ∀ n, FinPot.Eqv (omegaHaarSpectralPot (X.seq n)) (Y.seq n)) : MC (omegaHaarFormNorm q hq hp) where
  seq := X.seq
  mod := fun k => TreeN.maxN (X.mod (TreeN.succ k)) (Y.mod (TreeN.succ k))
  cauchy := fun k i j hi hj => by
    have hx := X.cauchy (TreeN.succ k) i j (TreeN.le_of_maxN_le_left hi) (TreeN.le_of_maxN_le_left hj)
    have hy := Y.cauchy (TreeN.succ k) i j (TreeN.le_of_maxN_le_right hi) (TreeN.le_of_maxN_le_right hj)
    apply omegaHaarFormNorm_graph_small hq hp ((X.seq i).sub (X.seq j)) k hx
    have hg : FinPot.Eqv (omegaHaarSpectralPot ((X.seq i).sub (X.seq j))) ((Y.seq i).sub (Y.seq j)) := by
      refine FinPot.Eqv.trans (omegaHaarSpectralPot_sub (X.seq i) (X.seq j)) ?_
      intro w
      change (omegaHaarSpectralPot (X.seq i)).fn w + -(omegaHaarSpectralPot (X.seq j)).fn w =
        (Y.seq i).fn w + -(Y.seq j).fn w
      rw [he i w,he j w]
    rw [(omegaHaarWeightedForm q hq).sq_congr hg]
    exact hy

theorem omegaHaarGraphFormMC_embed {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (X Y : MC (omegaHaarWeightedForm q hq))
    (he : ∀ n, FinPot.Eqv (omegaHaarSpectralPot (X.seq n)) (Y.seq n)) :
    omegaHaarFormEmbed hq hp (cls (omegaHaarGraphFormMC hq hp X Y he)) = cls X :=
  cls_eq_of_seq (fun _ => rfl)

theorem omegaHaarGraphFormMC_pair {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (X Y : MC (omegaHaarWeightedForm q hq))
    (he : ∀ n, FinPot.Eqv (omegaHaarSpectralPot (X.seq n)) (Y.seq n))
    (b : Comp (omegaHaarFormNorm q hq hp)) :
    cpair (cls (omegaHaarGraphFormMC hq hp X Y he)) b =
      cpair (Comp.add (cls X) (cls Y)) (omegaHaarFormEmbed hq hp b) := by
  induction b using Quotient.ind with
  | _ B =>
    apply TreeR.mkR_sound
    apply TOField.seqEquiv_of_eq
    intro n
    change omegaHaarWeightedPair (X.seq n) (B.seq n) +
      omegaHaarWeightedPair (omegaHaarSpectralPot (X.seq n)) (B.seq n) =
      omegaHaarWeightedPair ((X.seq n).add (Y.seq n)) (B.seq n)
    rw [omegaHaarWeightedPair_add_left (X.seq n) (Y.seq n) (B.seq n)]
    rw [omegaHaarWeightedPair_congr (he n) (FinPot.Eqv.refl (B.seq n))]

theorem omegaHaarTrackedGraph_form_pair {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (h : OmegaHaarTrackedOperatorGraph hq x y)
    (a b : Comp (omegaHaarFormNorm q hq hp)) (ha : omegaHaarFormEmbed hq hp a = x) :
    cpair a b = cpair (Comp.add x y) (omegaHaarFormEmbed hq hp b) := by
  obtain ⟨X,Y,hX,hY,_,_,he⟩ := h
  have hA : a = cls (omegaHaarGraphFormMC hq hp X Y he) := by
    apply omegaHaarFormEmbed_injective hq hp
    exact ha.trans ((omegaHaarGraphFormMC_embed hq hp X Y he).trans hX).symm
  rw [hA]
  exact (omegaHaarGraphFormMC_pair hq hp X Y he b).trans (by rw [hX,hY])

theorem omegaHaarTrackedGraph_iff_form_pair {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (hx : OmegaHaarTrackedBoundary q hq x) (hy : OmegaHaarTrackedBoundary q hq y)
    (a : Comp (omegaHaarFormNorm q hq hp)) (ha : omegaHaarFormEmbed hq hp a = x) :
    OmegaHaarTrackedOperatorGraph hq x y ↔ ∀ b : Comp (omegaHaarFormNorm q hq hp),
      cpair a b = cpair (Comp.add x y) (omegaHaarFormEmbed hq hp b) := by
  constructor
  · intro h b
    exact omegaHaarTrackedGraph_form_pair hq hp x y h a b ha
  · intro h
    apply (omegaHaarTrackedGraph_iff_finite_tests hq hp x y hx hy).mpr
    intro p
    have h1 := h (Energy.embed (omegaHaarFormNorm q hq hp) p)
    have h2 := omegaHaarFormEmbed_pair hq hp a p
    have h3 : omegaHaarFormEmbed hq hp (Energy.embed (omegaHaarFormNorm q hq hp) p) =
      Energy.embed (omegaHaarWeightedForm q hq) p := transfer_embed (omegaHaarFormNorm_dom hq hp) p
    rw [h3,cpair_add_left x y] at h1
    rw [ha] at h2
    rw [omegaCompletion_pair_embed_add (omegaHaarWeightedForm q hq) x p (omegaHaarSpectralPot p)] at h2
    exact (CRing.add_left_cancel (h1.symm.trans h2))

theorem omegaHaarTrackedResolvent_form_equation {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (t : OmegaHaarCompletion q hq)
    (ht : OmegaHaarTrackedBoundary q hq t) :
    ∃ a : Comp (omegaHaarFormNorm q hq hp), omegaHaarFormEmbed hq hp a = omegaHaarResolvent hq hp t ∧
      ∀ b : Comp (omegaHaarFormNorm q hq hp), cpair a b = cpair t (omegaHaarFormEmbed hq hp b) := by
  have hg := omegaHaarTrackedGraph_resolvent hq hp t ht
  obtain ⟨A,hA,_⟩ := omegaHaarTrackedGraph_formDomain hq hp _ _ hg
  refine ⟨cls A,hA,fun b => ?_⟩
  have he := omegaHaarTrackedGraph_form_pair hq hp _ _ hg (cls A) b hA
  rw [omegaHaarResolvent_completed_partition hq hp t] at he
  exact he

theorem omegaHaarFormEquation_unique {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (t : OmegaHaarCompletion q hq)
    (a a' : Comp (omegaHaarFormNorm q hq hp))
    (ha : ∀ b : Comp (omegaHaarFormNorm q hq hp), cpair a b = cpair t (omegaHaarFormEmbed hq hp b))
    (ha' : ∀ b : Comp (omegaHaarFormNorm q hq hp), cpair a' b = cpair t (omegaHaarFormEmbed hq hp b)) :
    a = a' := by
  apply omegaCompletionFiniteTests_separate (omegaHaarFormNorm q hq hp) a a'
  intro p
  exact (ha (Energy.embed (omegaHaarFormNorm q hq hp) p)).trans
    (ha' (Energy.embed (omegaHaarFormNorm q hq hp) p)).symm

end Rootless
end LocalStar
