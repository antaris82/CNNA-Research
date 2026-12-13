import Rootless_Global.G471HaarFormDepthProjection

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarFiniteDepthCut_fixed {q : TreeN} (H : TreeN) (p : FinPot q)
    (h : TreeN.PathLE p.dep H) :
    FinPot.Eqv (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) p) p := by
  intro w
  change omegaHaarDepthCutFactor H (Word.depth w) * p.fn w = p.fn w
  unfold omegaHaarDepthCutFactor
  by_cases hw : TreeN.PathLE (Word.depth w) H
  · rw [ite_eq_left hw,one_mul]
  · rw [ite_eq_right hw,zero_mul]
    cases TreeN.le_or_lt (Word.depth w) H with
    | inl hh => exact (hw hh).elim
    | inr hh =>
      exact (p.vanishFrom w (TreeN.succ_le_of_lt (TreeN.lt_of_le_of_lt h hh))).symm

theorem omegaHaarDepthCut_embed_fixed {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (H : TreeN) (p : FinPot q) (h : TreeN.PathLE p.dep H) :
    omegaHaarDepthCut hq H (Energy.embed (omegaHaarWeightedForm q hq) p) =
      Energy.embed (omegaHaarWeightedForm q hq) p :=
  (omegaHaarCompletedMultiplier_embed hq (omegaHaarDepthCutFactor H) (omegaHaarDepthCutFactor_sq_le H) p).trans
    ((embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr (omegaHaarFiniteDepthCut_fixed H p h))

theorem omegaHaarDepthCut_converges {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x : OmegaHaarCompletion q hq) : CompConvergesTo (fun H => omegaHaarDepthCut hq H x) x := by
  induction x using Quotient.ind with
  | _ X =>
    intro k
    let p := X.seq (X.mod (TreeN.succ k))
    let z := Energy.embed (omegaHaarWeightedForm q hq) p
    refine ⟨p.dep,fun H hH => ?_⟩
    have hclose : cdist2 (cls X) z ≤ TreeR.ofQ (eps (TreeN.succ k) * eps (TreeN.succ k)) :=
      Energy.density X (TreeN.succ k) _ (TreeN.le_refl _)
    have hc := omegaHaarCompletedMultiplier_distance_le hq (omegaHaarDepthCutFactor H)
      (omegaHaarDepthCutFactor_sq_le H) (cls X) z
    change cdist2 (omegaHaarDepthCut hq H (cls X)) (omegaHaarDepthCut hq H z) ≤ cdist2 (cls X) z at hc
    have hz : omegaHaarDepthCut hq H z = z := omegaHaarDepthCut_embed_fixed hq H p hH
    rw [hz] at hc
    have hb : cdist2 z (cls X) ≤ TreeR.ofQ (eps (TreeN.succ k) * eps (TreeN.succ k)) := by
      rw [Energy.cdist2_comm z (cls X)]
      exact hclose
    exact Energy.cdist2_tri_eps (TreeR.le_trans hc hclose) hb

theorem omegaHaarFormDepthCut_distance_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (H : TreeN) (x y : Comp (omegaHaarFormNorm q hq hp)) :
    cdist2 (omegaHaarFormDepthCut hq hp H x) (omegaHaarFormDepthCut hq hp H y) ≤ cdist2 x y := by
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      let Q := omegaHaarFormNorm q hq hp
      change TreeR.mkR (MC.pairCSeq (MC.sub (omegaHaarFormDepthCutMC hq hp H X) (omegaHaarFormDepthCutMC hq hp H Y))
        (MC.sub (omegaHaarFormDepthCutMC hq hp H X) (omegaHaarFormDepthCutMC hq hp H Y))) ≤
        TreeR.mkR (MC.pairCSeq (MC.sub X Y) (MC.sub X Y))
      apply Energy.mkR_le_mkR TreeN.zero
      intro n _
      change Q.sq ((omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) (X.seq n)).sub
        (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) (Y.seq n))) ≤ Q.sq ((X.seq n).sub (Y.seq n))
      rw [Q.sq_congr (omegaHaarLevelMultiplier_sub (omegaHaarDepthCutFactor H) (X.seq n) (Y.seq n)).symm]
      exact omegaHaarFormDepthCut_sq_le hq hp H ((X.seq n).sub (Y.seq n))

theorem omegaHaarFormDepthCut_embed_fixed {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (H : TreeN) (p : FinPot q) (h : TreeN.PathLE p.dep H) :
    omegaHaarFormDepthCut hq hp H (Energy.embed (omegaHaarFormNorm q hq hp) p) =
      Energy.embed (omegaHaarFormNorm q hq hp) p := by
  apply omegaHaarFormEmbed_injective hq hp
  exact (omegaHaarFormDepthCut_embed_compat hq hp H _).trans
    ((congrArg (omegaHaarDepthCut hq H) (transfer_embed (omegaHaarFormNorm_dom hq hp) p)).trans
      ((omegaHaarDepthCut_embed_fixed hq H p h).trans (transfer_embed (omegaHaarFormNorm_dom hq hp) p).symm))

theorem omegaHaarFormDepthCut_converges {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : Comp (omegaHaarFormNorm q hq hp)) :
    CompConvergesTo (fun H => omegaHaarFormDepthCut hq hp H x) x := by
  induction x using Quotient.ind with
  | _ X =>
    intro k
    let p := X.seq (X.mod (TreeN.succ k))
    let z := Energy.embed (omegaHaarFormNorm q hq hp) p
    refine ⟨p.dep,fun H hH => ?_⟩
    have hclose : cdist2 (cls X) z ≤ TreeR.ofQ (eps (TreeN.succ k) * eps (TreeN.succ k)) :=
      Energy.density X (TreeN.succ k) _ (TreeN.le_refl _)
    have hc := omegaHaarFormDepthCut_distance_le hq hp H (cls X) z
    have hz : omegaHaarFormDepthCut hq hp H z = z := omegaHaarFormDepthCut_embed_fixed hq hp H p hH
    rw [hz] at hc
    have hb : cdist2 z (cls X) ≤ TreeR.ofQ (eps (TreeN.succ k) * eps (TreeN.succ k)) := by
      rw [Energy.cdist2_comm z (cls X)]
      exact hclose
    exact Energy.cdist2_tri_eps (TreeR.le_trans hc hclose) hb

theorem omegaHaarTrackedGraph_depthCut_converges {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) (h : OmegaHaarTrackedOperatorGraph hq x y) :
    (∀ H, OmegaHaarTrackedOperatorGraph hq (omegaHaarDepthCut hq H x) (omegaHaarDepthCut hq H y)) ∧
    CompConvergesTo (fun H => omegaHaarDepthCut hq H x) x ∧
    CompConvergesTo (fun H => omegaHaarDepthCut hq H y) y :=
  ⟨fun H => omegaHaarDepthCut_graph hq H x y h,omegaHaarDepthCut_converges hq x,omegaHaarDepthCut_converges hq y⟩

end Rootless
end LocalStar
