import Rootless_Global.G461HaarFormOperatorRepresentation

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarCompletedMultiplier_norm_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) (x : OmegaHaarCompletion q hq) :
    cnorm2 (omegaHaarCompletedMultiplier hq s hs x) ≤ cnorm2 x := by
  induction x using Quotient.ind with
  | _ X =>
    change TreeR.mkR (MC.pairCSeq (omegaHaarLevelMultiplierMC hq s hs X)
      (omegaHaarLevelMultiplierMC hq s hs X)) ≤ TreeR.mkR (MC.pairCSeq X X)
    apply Energy.mkR_le_mkR TreeN.zero
    intro n _
    exact omegaHaarLevelMultiplier_sq_le hq s hs (X.seq n)

theorem omegaHaarSpectralPot_multiplier {q : TreeN} (s : TreeN → QStar) (p : FinPot q) :
    FinPot.Eqv (omegaHaarSpectralPot (omegaHaarLevelMultiplier s p))
      (omegaHaarLevelMultiplier s (omegaHaarSpectralPot p)) := by
  intro w
  change omegaHaarWordRate q w * (s (Word.depth w) * p.fn w) =
    s (Word.depth w) * (omegaHaarWordRate q w * p.fn w)
  exact mul_left_comm _ _ _

theorem omegaHaarTrackedGraph_multiplier {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) (x y : OmegaHaarCompletion q hq)
    (h : OmegaHaarTrackedOperatorGraph hq x y) :
    OmegaHaarTrackedOperatorGraph hq (omegaHaarCompletedMultiplier hq s hs x)
      (omegaHaarCompletedMultiplier hq s hs y) := by
  obtain ⟨X,Y,hX,hY,hBX,hBY,he⟩ := h
  refine ⟨omegaHaarLevelMultiplierMC hq s hs X,omegaHaarLevelMultiplierMC hq s hs Y,
    ?_,?_,fun n => omegaHaarLevelMultiplier_balanced s (X.seq n) (hBX n),
    fun n => omegaHaarLevelMultiplier_balanced s (Y.seq n) (hBY n),fun n => ?_⟩
  · rw [← hX]
    rfl
  · rw [← hY]
    rfl
  · exact FinPot.Eqv.trans (omegaHaarSpectralPot_multiplier s (X.seq n))
      (omegaHaarLevelMultiplier_congr s (he n))

def omegaHaarDepthCutFactor (H n : TreeN) : QStar := if TreeN.PathLE n H then 𝟙 else 𝟘

theorem omegaHaarDepthCutFactor_sq_le (H n : TreeN) :
    omegaHaarDepthCutFactor H n * omegaHaarDepthCutFactor H n ≤ 𝟙 := by
  unfold omegaHaarDepthCutFactor
  by_cases h : TreeN.PathLE n H
  · rw [ite_eq_left h,one_mul]
    exact TOField.le_refl _
  · rw [ite_eq_right h,mul_zero]
    exact zero_le_one

def omegaHaarDepthCut {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (H : TreeN) :
    OmegaHaarCompletion q hq → OmegaHaarCompletion q hq :=
  omegaHaarCompletedMultiplier hq (omegaHaarDepthCutFactor H) (omegaHaarDepthCutFactor_sq_le H)

theorem omegaHaarDepthCut_graph {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (H : TreeN)
    (x y : OmegaHaarCompletion q hq) (h : OmegaHaarTrackedOperatorGraph hq x y) :
    OmegaHaarTrackedOperatorGraph hq (omegaHaarDepthCut hq H x) (omegaHaarDepthCut hq H y) :=
  omegaHaarTrackedGraph_multiplier hq _ _ x y h

theorem omegaHaarDepthCut_graph_value {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (H : TreeN)
    (x y : OmegaHaarCompletion q hq) (h : OmegaHaarTrackedOperatorGraph hq x y)
    (p : FinPot q) (hp : OmegaHaarFiniteBalanced p)
    (he : omegaHaarDepthCut hq H x = Energy.embed (omegaHaarWeightedForm q hq) p) :
    omegaHaarDepthCut hq H y = Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p) := by
  have hg := omegaHaarDepthCut_graph hq H x y h
  rw [he] at hg
  exact omegaHaarTrackedGraph_single_valued hq (Energy.embed (omegaHaarWeightedForm q hq) p) _ _ hg
    (omegaHaarTrackedGraph_finite hq p hp)

theorem omegaHaarDepthCut_graph_norm_bound {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (H : TreeN)
    (x y : OmegaHaarCompletion q hq) (h : OmegaHaarTrackedOperatorGraph hq x y)
    (p : FinPot q) (hp : OmegaHaarFiniteBalanced p)
    (he : omegaHaarDepthCut hq H x = Energy.embed (omegaHaarWeightedForm q hq) p) :
    TreeR.ofQ ((omegaHaarWeightedForm q hq).sq (omegaHaarSpectralPot p)) ≤ cnorm2 y := by
  have hv := omegaHaarDepthCut_graph_value hq H x y h p hp he
  have hb := omegaHaarCompletedMultiplier_norm_le hq (omegaHaarDepthCutFactor H)
    (omegaHaarDepthCutFactor_sq_le H) y
  change cnorm2 (omegaHaarDepthCut hq H y) ≤ cnorm2 y at hb
  rw [hv] at hb
  change cpair (Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p))
    (Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarSpectralPot p)) ≤ cnorm2 y at hb
  rw [cpair_embed] at hb
  exact hb

theorem omegaCompletion_norm_rational_bound {q : TreeN} (Q : PosForm q) (y : Comp Q) :
    ∃ M : QStar, cnorm2 y ≤ TreeR.ofQ M := by
  induction y using Quotient.ind with
  | _ Y =>
    refine ⟨natCast (twoPow Y.bnd),?_⟩
    exact Energy.mkR_le_ofQ (Y.mod TreeN.zero) (fun n hn => Y.sq_le_bnd hn)

theorem omegaHaarTrackedGraph_uniform_cut_budget {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) (h : OmegaHaarTrackedOperatorGraph hq x y) :
    ∃ M : QStar, ∀ (H : TreeN) (p : FinPot q), OmegaHaarFiniteBalanced p →
      omegaHaarDepthCut hq H x = Energy.embed (omegaHaarWeightedForm q hq) p →
      (omegaHaarWeightedForm q hq).sq (omegaHaarSpectralPot p) ≤ M := by
  obtain ⟨M,hM⟩ := omegaCompletion_norm_rational_bound (omegaHaarWeightedForm q hq) y
  refine ⟨M,fun H p hp he => ?_⟩
  exact TreeR.le_of_ofQ_le (TreeR.le_trans (omegaHaarDepthCut_graph_norm_bound hq H x y h p hp he) hM)

theorem omegaHaarUnboundedCut_excludes_graph {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x : OmegaHaarCompletion q hq)
    (h : ∀ M : QStar, ∃ (H : TreeN) (p : FinPot q), OmegaHaarFiniteBalanced p ∧
      omegaHaarDepthCut hq H x = Energy.embed (omegaHaarWeightedForm q hq) p ∧
      M < (omegaHaarWeightedForm q hq).sq (omegaHaarSpectralPot p)) :
    ¬ ∃ y, OmegaHaarTrackedOperatorGraph hq x y := by
  intro hg
  obtain ⟨y,hy⟩ := hg
  obtain ⟨M,hM⟩ := omegaHaarTrackedGraph_uniform_cut_budget hq x y hy
  obtain ⟨H,p,hp,he,hlt⟩ := h M
  exact (not_lt_of_le (hM H p hp he)) hlt

end Rootless
end LocalStar
