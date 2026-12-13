import Rootless_Global.G506RationalPrimitiveTruncation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealTailTight_finiteRationalApprox (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (hU : OmegaRealTailTight U) (n : TreeN) :
    ∃ A : List (OmegaOrientedEdge TreeN.zero), NodupL A ∧
      ∃ V : OmegaNode TreeN.zero → QStar,
        (∀ e, ¬ InL e A → omegaEdgeDrop TreeN.zero V e = 𝟘) ∧
        (TreeR.ofQ (V root) + -U root)*(TreeR.ofQ (V root) + -U root) ≤ TreeR.ofQ (epsq n) ∧
        ∀ F, NodupL F → omegaRealEnergyOn (fun v => TreeR.ofQ (V v) + -U v) F ≤ TreeR.ofQ (epsq n) := by
  obtain ⟨A,hA,hr⟩ := hU (TreeN.succ (n+n))
  obtain ⟨a,ha⟩ := TreeR.exists_rat_close (U root) (TreeN.succ n)
  obtain ⟨c,hc⟩ := omegaFiniteRealEdges_rationalApprox A U (TreeN.succ (omegaSelectedSoftPrecisionIndex A (n+n)))
  exact ⟨A,hA,omegaRationalPrimitiveTruncation root A a c,
    omegaRationalPrimitiveTruncation_outside root A a c,
    omegaRationalPrimitiveTruncation_anchor_error root U A a c n ha,
    omegaRationalPrimitiveTruncation_stage_error root U A hA a c n hc hr⟩

theorem omegaRealTailTight_of_finiteRationalApprox (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : ∀ n : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero), NodupL A ∧
      ∃ V : OmegaNode TreeN.zero → QStar,
        (∀ e, ¬ InL e A → omegaEdgeDrop TreeN.zero V e = 𝟘) ∧
        (TreeR.ofQ (V root) + -U root)*(TreeR.ofQ (V root) + -U root) ≤ TreeR.ofQ (epsq n) ∧
        ∀ F, NodupL F → omegaRealEnergyOn (fun v => TreeR.ofQ (V v) + -U v) F ≤ TreeR.ofQ (epsq n)) :
    OmegaRealTailTight U := by
  intro k
  obtain ⟨A,hA,V,hV,_,hE⟩ := h k
  refine ⟨A,hA,?_⟩
  intro F hF
  have hs : SComplex.sumRL F (omegaRealPrimitiveExteriorCost U A) ≤
      omegaRealEnergyOn (fun v => TreeR.ofQ (V v) + -U v) F := by
    apply SComplex.sumRL_le
    intro e _
    unfold omegaRealPrimitiveExteriorCost
    cases he : memB e A with
    | true => exact omegaRealEdgeCost_nonneg _ _
    | false =>
      unfold omegaRealEdgeCost
      rw [omegaRealEdgeDrop_sub,omegaRealEdgeDrop_ofQ,hV e ((memB_false_iff e A).mp he),TreeR.ofQ_zero,zero_add,neg_mul_neg]
      exact TreeR.le_refl _
  exact TreeR.le_trans hs (TreeR.le_trans (hE F hF) (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps k)))

theorem omegaRealTailTight_stableCylinderApprox (q : TreeN) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (hU : OmegaRealTailTight U) (n : TreeN) :
    ∃ C : OmegaFiniteCylinderCode q, ∃ V : OmegaNode TreeN.zero → QStar,
      (∀ j w, Word.depth w = j+C.depth → V (omegaSelectedWordNode TreeN.zero root w) = omegaFiniteCylinderAt C j w) ∧
      (TreeR.ofQ (V root) + -U root)*(TreeR.ofQ (V root) + -U root) ≤ TreeR.ofQ (epsq n) ∧
      ∀ F, NodupL F → omegaRealEnergyOn (fun v => TreeR.ofQ (V v) + -U v) F ≤ TreeR.ofQ (epsq n) := by
  obtain ⟨A,_,V,hV,hroot,hE⟩ := omegaRealTailTight_finiteRationalApprox root U hU n
  exact ⟨omegaFiniteGradientCylinderCode q root A V,V,omegaFiniteGradientCylinder_stable q root A V hV,hroot,hE⟩

structure OmegaPrimitiveTruncationData (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar) where
  cuts : TreeN → List (OmegaOrientedEdge TreeN.zero)
  nodup : ∀ n, NodupL (cuts n)
  tail : ∀ n, OmegaRealPrimitiveExteriorBound U (cuts n) (eps (TreeN.succ (n+n)))
  anchorName : CSeq QStar
  anchorValue : TreeR.mkR anchorName = U root
  edgeNames : TreeN → OmegaOrientedEdge TreeN.zero → CSeq QStar
  edgeValues : ∀ n e, InL e (cuts n) → TreeR.mkR (edgeNames n e) = omegaRealEdgeDrop U e

def omegaPrimitiveTruncationStage (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (D : OmegaPrimitiveTruncationData root U) (n : TreeN) : OmegaNode TreeN.zero → QStar :=
  omegaRationalPrimitiveTruncation root (D.cuts n) (TreeR.approxAt D.anchorName (TreeN.succ n))
    (fun e => TreeR.approxAt (D.edgeNames n e) (TreeN.succ (omegaSelectedSoftPrecisionIndex (D.cuts n) (n+n))))

def omegaPrimitiveTruncationCode (q : TreeN) (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (D : OmegaPrimitiveTruncationData root U) (n : TreeN) : OmegaFiniteCylinderCode q :=
  omegaFiniteGradientCylinderCode q root (D.cuts n) (omegaPrimitiveTruncationStage root U D n)

theorem omegaPrimitiveTruncationStage_stable (q : TreeN) (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (D : OmegaPrimitiveTruncationData root U) :
    ∀ n j w, Word.depth w = j+(omegaPrimitiveTruncationCode q root U D n).depth →
      omegaPrimitiveTruncationStage root U D n (omegaSelectedWordNode TreeN.zero root w) =
        omegaFiniteCylinderAt (omegaPrimitiveTruncationCode q root U D n) j w := by
  intro n
  apply omegaFiniteGradientCylinder_stable q root (D.cuts n) (omegaPrimitiveTruncationStage root U D n)
  intro e he
  exact omegaRationalPrimitiveTruncation_outside root (D.cuts n) _ _ e he

theorem omegaPrimitiveTruncationStage_error (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (D : OmegaPrimitiveTruncationData root U) (n : TreeN) :
    (TreeR.ofQ (omegaPrimitiveTruncationStage root U D n root) + -U root)*
      (TreeR.ofQ (omegaPrimitiveTruncationStage root U D n root) + -U root) ≤ TreeR.ofQ (epsq n) ∧
      ∀ F, NodupL F → omegaRealEnergyOn (fun v => TreeR.ofQ (omegaPrimitiveTruncationStage root U D n v) + -U v) F ≤ TreeR.ofQ (epsq n) := by
  constructor
  · unfold omegaPrimitiveTruncationStage
    apply omegaRationalPrimitiveTruncation_anchor_error
    rw [← D.anchorValue]
    exact TreeR.approxAt_close D.anchorName (TreeN.succ n)
  · unfold omegaPrimitiveTruncationStage
    apply omegaRationalPrimitiveTruncation_stage_error root U (D.cuts n) (D.nodup n) _ _ n _ (D.tail n)
    intro e he
    rw [← D.edgeValues n e he]
    exact TreeR.approxAt_close (D.edgeNames n e) (TreeN.succ (omegaSelectedSoftPrecisionIndex (D.cuts n) (n+n)))

theorem omegaPrimitiveTruncation_formDomain (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U) :
    ∃ f : OmegaHaarCompletion _ hq, OmegaHaarTrackedFormDomain hq hp f ∧ OmegaRealCylinderTraceOf hq root U f := by
  apply omegaPrimitiveTrace_formDomain_of_stableApproximants b root hq hp hpos
    (omegaPrimitiveTruncationCode (TreeN.succ (TreeN.succ b)) root U D)
    (fun n v => TreeR.ofQ (omegaPrimitiveTruncationStage root U D n v)) U
    (fun n j w hw => congrArg TreeR.ofQ (omegaPrimitiveTruncationStage_stable _ root U D n j w hw)) (fun k => k)
  intro k n hn
  have hs := omegaPrimitiveTruncationStage_error root U D n
  exact ⟨Energy.le_epsq_mono hs.1 hn,fun F hF => Energy.le_epsq_mono (hs.2 F hF) hn⟩

theorem omegaPrimitiveTruncationData_tailTight (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (D : OmegaPrimitiveTruncationData root U) : OmegaRealTailTight U := by
  apply omegaRealTailTight_of_finiteRationalApprox root U
  intro n
  have h := omegaPrimitiveTruncationStage_error root U D n
  exact ⟨D.cuts n,D.nodup n,omegaPrimitiveTruncationStage root U D n,
    (fun e he => omegaRationalPrimitiveTruncation_outside root (D.cuts n) _ _ e he),h.1,h.2⟩

end Rootless
end LocalStar
