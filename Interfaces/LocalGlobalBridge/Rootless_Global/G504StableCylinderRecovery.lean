import Rootless_Global.G503PrimitiveStrongTraceRecovery

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealTrace_of_stableCylinderCode {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (C : OmegaFiniteCylinderCode q)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : ∀ j w, Word.depth w = j+C.depth →
      U (omegaSelectedWordNode TreeN.zero root w) = TreeR.ofQ (omegaFiniteCylinderAt C j w)) :
    OmegaRealCylinderTraceOf hq root U (Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq C)) := by
  intro k
  refine ⟨C.depth,fun H hH => ?_⟩
  obtain ⟨j,hj⟩ := TreeN.exists_of_le hH
  have he : H = j+C.depth := by rw [hj,TreeN.add_comm C.depth j]
  rw [he]
  let f := omegaFiniteCylinderAt C j
  refine ⟨f,?_,?_⟩
  · have hb : omegaRealTraceCylinderEmbed hq (j+C.depth) f =
        Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq C) :=
      (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr (omegaCylinderCodePot_refinement hq C j)
    rw [hb,Energy.cdist2_embed,(omegaHaarWeightedForm q hq).sq_sub_self]
    exact TreeR.ofQ_le_ofQ (epsq_nonneg' k)
  · have h0 := omegaRealCylinderPair_square_bound q (j+C.depth) hq
      (fun w => U (omegaSelectedWordNode TreeN.zero root w) + -TreeR.ofQ (f w)) 𝟘 (by
        intro w hw
        rw [h j w (omegaSectorWords_depth q (j+C.depth) w hw)]
        change (TreeR.ofQ (f w) + -TreeR.ofQ (f w)) * (TreeR.ofQ (f w) + -TreeR.ofQ (f w)) ≤ TreeR.ofQ 𝟘
        rw [add_neg_cancel,mul_zero,TreeR.ofQ_zero]
        exact TreeR.le_refl _)
    exact TreeR.le_trans h0 (TreeR.ofQ_le_ofQ (epsq_nonneg' k))

theorem omegaPrimitiveTrace_formDomain_of_stableApproximants
    (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (C : TreeN → OmegaFiniteCylinderCode (TreeN.succ (TreeN.succ b)))
    (A : TreeN → OmegaNode TreeN.zero → TreeR QStar) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hC : ∀ n j w, Word.depth w = j+(C n).depth →
      A n (omegaSelectedWordNode TreeN.zero root w) = TreeR.ofQ (omegaFiniteCylinderAt (C n) j w))
    (m : TreeN → TreeN)
    (hm : ∀ k n, TreeN.PathLE (m k) n →
      (A n root + -U root) * (A n root + -U root) ≤ TreeR.ofQ (epsq k) ∧
      ∀ F, NodupL F → omegaRealEnergyOn (fun v => A n v + -U v) F ≤ TreeR.ofQ (epsq k)) :
    ∃ f : OmegaHaarCompletion _ hq, OmegaHaarTrackedFormDomain hq hp f ∧ OmegaRealCylinderTraceOf hq root U f :=
  omegaPrimitiveTrace_formDomain_of_strongApprox b root hq hp hpos (fun n => omegaCylinderCodePot hq (C n))
    (fun n => omegaHaarWordPot_balanced (omegaLevelHaarAnalyze _ hq (C n).depth (C n).data)) A U
    (fun n => omegaRealTrace_of_stableCylinderCode hq root (C n) (A n) (hC n)) m hm

end Rootless
end LocalStar
