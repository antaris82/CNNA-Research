import Rootless_Global.G470HaarProjectionFormCompatibility

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarFormMultiplier_symmetric {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (s : TreeN → QStar) (p r : FinPot q) :
    (omegaHaarFormNorm q hq hp).form (omegaHaarLevelMultiplier s p) r =
      (omegaHaarFormNorm q hq hp).form p (omegaHaarLevelMultiplier s r) := by
  change omegaHaarWeightedPair (omegaHaarLevelMultiplier s p) r +
    omegaHaarWeightedPair (omegaHaarSpectralPot (omegaHaarLevelMultiplier s p)) r =
    omegaHaarWeightedPair p (omegaHaarLevelMultiplier s r) +
    omegaHaarWeightedPair (omegaHaarSpectralPot p) (omegaHaarLevelMultiplier s r)
  rw [omegaHaarLevelMultiplier_symmetric s p r]
  rw [omegaHaarWeightedPair_congr (omegaHaarSpectralPot_multiplier s p) (FinPot.Eqv.refl r)]
  rw [omegaHaarLevelMultiplier_symmetric s (omegaHaarSpectralPot p) r]

theorem omegaHaarFiniteDepthCut_idempotent {q : TreeN} (H : TreeN) (p : FinPot q) :
    FinPot.Eqv (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H)
      (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) p))
      (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) p) := by
  intro w
  change omegaHaarDepthCutFactor H (Word.depth w) * (omegaHaarDepthCutFactor H (Word.depth w) * p.fn w) =
    omegaHaarDepthCutFactor H (Word.depth w) * p.fn w
  unfold omegaHaarDepthCutFactor
  by_cases h : TreeN.PathLE (Word.depth w) H
  · simp only [ite_eq_left h,one_mul]
  · simp only [ite_eq_right h,zero_mul]

theorem omegaHaarFormDepthCut_pythagoras {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (H : TreeN) (p : FinPot q) :
    (omegaHaarFormNorm q hq hp).sq p =
      (omegaHaarFormNorm q hq hp).sq (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) p) +
      (omegaHaarFormNorm q hq hp).sq (p.sub (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) p)) := by
  let Q := omegaHaarFormNorm q hq hp
  let r := omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) p
  have hid : FinPot.Eqv (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) r) r :=
    omegaHaarFiniteDepthCut_idempotent H p
  have he : Q.form p r = Q.sq r :=
    ((omegaHaarFormMultiplier_symmetric hq hp (omegaHaarDepthCutFactor H) p r).trans
      (Q.congr (FinPot.Eqv.refl p) hid)).symm
  have hs : Q.sq (p.sub r) = Q.sq p + -Q.sq r := by
    rw [Q.sq_sub p r,he]
    exact LocalStar.sub_add_cancel' (Q.sq p + -Q.sq r) (Q.sq r)
  change Q.sq p = Q.sq r + Q.sq (p.sub r)
  rw [hs,← add_assoc (Q.sq r) (Q.sq p) (-Q.sq r),add_comm (Q.sq r) (Q.sq p),
    add_assoc (Q.sq p) (Q.sq r) (-Q.sq r),add_neg_cancel,add_zero]

theorem omegaHaarFormDepthCut_sq_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (H : TreeN) (p : FinPot q) :
    (omegaHaarFormNorm q hq hp).sq (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) p) ≤
      (omegaHaarFormNorm q hq hp).sq p := by
  rw [omegaHaarFormDepthCut_pythagoras hq hp H p]
  exact le_add_of_nonneg_right ((omegaHaarFormNorm q hq hp).sq_nonneg _)

def omegaHaarFormDepthCutMC {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (H : TreeN) (X : MC (omegaHaarFormNorm q hq hp)) : MC (omegaHaarFormNorm q hq hp) where
  seq := fun n => omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) (X.seq n)
  mod := X.mod
  cauchy := by
    intro k i j hi hj
    let Q := omegaHaarFormNorm q hq hp
    change Q.sq ((omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) (X.seq i)).sub
      (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) (X.seq j))) ≤ _
    rw [Q.sq_congr (omegaHaarLevelMultiplier_sub (omegaHaarDepthCutFactor H) (X.seq i) (X.seq j)).symm]
    exact le_trans (omegaHaarFormDepthCut_sq_le hq hp H _) (X.cauchy k i j hi hj)

theorem omegaHaarFormDepthCutMC_resp {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (H : TreeN) {X Y : MC (omegaHaarFormNorm q hq hp)}
    (h : MRel _ X Y) : MRel _ (omegaHaarFormDepthCutMC hq hp H X) (omegaHaarFormDepthCutMC hq hp H Y) := by
  intro k
  obtain ⟨N,hN⟩ := h k
  refine ⟨N,fun n hn => ?_⟩
  let Q := omegaHaarFormNorm q hq hp
  change Q.sq ((omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) (X.seq n)).sub
    (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) (Y.seq n))) ≤ _
  rw [Q.sq_congr (omegaHaarLevelMultiplier_sub (omegaHaarDepthCutFactor H) (X.seq n) (Y.seq n)).symm]
  exact le_trans (omegaHaarFormDepthCut_sq_le hq hp H _) (hN n hn)

def omegaHaarFormDepthCut {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (H : TreeN) : Comp (omegaHaarFormNorm q hq hp) → Comp (omegaHaarFormNorm q hq hp) :=
  Quotient.lift (fun X => cls (omegaHaarFormDepthCutMC hq hp H X))
    (fun _ _ h => (cls_eq_iff _ _).mpr (omegaHaarFormDepthCutMC_resp hq hp H h))

theorem omegaHaarFormDepthCut_embed_compat {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (H : TreeN) (x : Comp (omegaHaarFormNorm q hq hp)) :
    omegaHaarFormEmbed hq hp (omegaHaarFormDepthCut hq hp H x) =
      omegaHaarDepthCut hq H (omegaHaarFormEmbed hq hp x) := by
  induction x using Quotient.ind with
  | _ X =>
    let h := omegaHaarFormNorm_dom hq hp
    change cls (MC.transfer h (omegaHaarFormDepthCutMC hq hp H X)) =
      cls (omegaHaarLevelMultiplierMC hq (omegaHaarDepthCutFactor H) (omegaHaarDepthCutFactor_sq_le H) (MC.transfer h X))
    exact cls_eq_of_seq (fun _ => rfl)

theorem omegaHaarFormDepthCut_norm_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (H : TreeN) (x : Comp (omegaHaarFormNorm q hq hp)) :
    cnorm2 (omegaHaarFormDepthCut hq hp H x) ≤ cnorm2 x := by
  induction x using Quotient.ind with
  | _ X =>
    change TreeR.mkR (MC.pairCSeq (omegaHaarFormDepthCutMC hq hp H X) (omegaHaarFormDepthCutMC hq hp H X)) ≤
      TreeR.mkR (MC.pairCSeq X X)
    apply Energy.mkR_le_mkR TreeN.zero
    intro n _
    exact omegaHaarFormDepthCut_sq_le hq hp H (X.seq n)

theorem omegaHaarFormDepthCut_uniform_budget {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : OmegaHaarCompletion q hq)
    (h : OmegaHaarTrackedFormDomain hq hp x) :
    ∃ M : QStar, ∀ (H : TreeN) (p : FinPot q),
      omegaHaarDepthCut hq H x = Energy.embed (omegaHaarWeightedForm q hq) p → (omegaHaarFormNorm q hq hp).sq p ≤ M := by
  obtain ⟨X,hX,_⟩ := h
  let a : Comp (omegaHaarFormNorm q hq hp) := cls X
  have ha : omegaHaarFormEmbed hq hp a = x := hX
  obtain ⟨M,hM⟩ := omegaCompletion_norm_rational_bound (omegaHaarFormNorm q hq hp) a
  refine ⟨M,fun H p he => ?_⟩
  have hc : omegaHaarFormDepthCut hq hp H a = Energy.embed (omegaHaarFormNorm q hq hp) p := by
    apply omegaHaarFormEmbed_injective hq hp
    exact (omegaHaarFormDepthCut_embed_compat hq hp H a).trans
      ((congrArg (omegaHaarDepthCut hq H) ha).trans (he.trans (transfer_embed (omegaHaarFormNorm_dom hq hp) p).symm))
  have hb := omegaHaarFormDepthCut_norm_le hq hp H a
  rw [hc] at hb
  change cpair (Energy.embed (omegaHaarFormNorm q hq hp) p) (Energy.embed (omegaHaarFormNorm q hq hp) p) ≤ cnorm2 a at hb
  rw [cpair_embed] at hb
  exact TreeR.le_of_ofQ_le (TreeR.le_trans hb hM)

theorem omegaHaarUnboundedFormCut_excludes_domain {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : OmegaHaarCompletion q hq)
    (h : ∀ M : QStar, ∃ (H : TreeN) (p : FinPot q),
      omegaHaarDepthCut hq H x = Energy.embed (omegaHaarWeightedForm q hq) p ∧
      M < (omegaHaarFormNorm q hq hp).sq p) : ¬ OmegaHaarTrackedFormDomain hq hp x := by
  intro hd
  obtain ⟨M,hM⟩ := omegaHaarFormDepthCut_uniform_budget hq hp x hd
  obtain ⟨H,p,he,hlt⟩ := h M
  exact (not_lt_of_le (hM H p he)) hlt

end Rootless
end LocalStar
