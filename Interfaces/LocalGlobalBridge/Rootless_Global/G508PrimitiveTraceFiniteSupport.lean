import Rootless_Global.G507PrimitiveTruncationRecovery
import Rootless_Global.G496HaarLiftParameterIndependence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaFiniteRealEdgeNames_exists (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → TreeR QStar) :
    ∃ names : OmegaOrientedEdge TreeN.zero → CSeq QStar,
      ∀ e, InL e F → TreeR.mkR (names e) = omegaRealEdgeDrop U e := by
  induction F with
  | nil => exact ⟨fun _ => constSeq 𝟘,fun _ h => False.elim h⟩
  | cons d F ih =>
    obtain ⟨names,hnames⟩ := ih
    obtain ⟨s,hs⟩ := TreeR.exists_rep (omegaRealEdgeDrop U d)
    refine ⟨fun e => if e = d then s else names e,?_⟩
    intro e he
    by_cases h : e = d
    · dsimp only
      rw [ite_eq_left h,h]
      exact hs
    · dsimp only
      rw [ite_eq_right h]
      exact hnames e (he.resolve_left h)

theorem omegaRealFiniteGradient_exterior_zero (U : OmegaNode TreeN.zero → TreeR QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (hU : ∀ e, ¬ InL e A → omegaRealEdgeDrop U e = 𝟘)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    SComplex.sumRL F (omegaRealPrimitiveExteriorCost U A) = 𝟘 := by
  have hz : ∀ e, omegaRealPrimitiveExteriorCost U A e = 𝟘 := by
    intro e
    unfold omegaRealPrimitiveExteriorCost
    cases he : memB e A with
    | true => rfl
    | false =>
      unfold omegaRealEdgeCost
      rw [hU e ((memB_false_iff e A).mp he),zero_mul]
      rfl
  induction F with
  | nil => rfl
  | cons e F ih => rw [SComplex.sumRL_cons,hz e,ih,zero_add]

theorem omegaRealFiniteGradient_truncationData (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (hU : ∀ e, ¬ InL e A → omegaRealEdgeDrop U e = 𝟘) :
    Nonempty (OmegaPrimitiveTruncationData root U) := by
  obtain ⟨a,ha⟩ := TreeR.exists_rep (U root)
  obtain ⟨names,hnames⟩ := omegaFiniteRealEdgeNames_exists A U
  refine ⟨{ cuts := fun _ => A, nodup := fun _ => hA,
             anchorName := a, anchorValue := ha, edgeNames := fun _ => names, edgeValues := fun _ => hnames,
             tail := ?_ }⟩
  intro n F _
  rw [omegaRealFiniteGradient_exterior_zero U A hU F,← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg _)

theorem omegaRealFiniteGradient_formDomain (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (U : OmegaNode TreeN.zero → TreeR QStar) (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (hU : ∀ e, ¬ InL e A → omegaRealEdgeDrop U e = 𝟘) :
    ∃ f : OmegaHaarCompletion _ hq, OmegaHaarTrackedFormDomain hq hp f ∧ OmegaRealCylinderTraceOf hq root U f := by
  obtain ⟨D⟩ := omegaRealFiniteGradient_truncationData root U A hA hU
  exact omegaPrimitiveTruncation_formDomain b root hq hp hpos U D

theorem omegaHaarTrackedFormDomain_hasTailTightRealization (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (f : OmegaHaarCompletion _ hq) (hf : OmegaHaarTrackedFormDomain hq hp f) :
    ∃ U : OmegaNode TreeN.zero → TreeR QStar, OmegaRealTailTight U ∧ OmegaRealCylinderTraceOf hq root U f := by
  obtain ⟨X,hX,hB⟩ := hf
  let x := cls X
  let z := TreeZ.zeroZ
  let label := TreeN.succ TreeN.zero
  let hl : label ≠ TreeN.zero := TreeN.succ_ne_zero TreeN.zero
  have hx : omegaHaarFormEmbed hq hp x = f := hX
  have hb : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp x) := by
    rw [hx]
    exact omegaHaarTrackedFormDomain_boundary hq hp f ⟨X,hX,hB⟩
  have ht := omegaHaarRealLift_trace_balanced b root hq hp hpos z label hl x hb
  rw [hx] at ht
  exact ⟨omegaHaarRealLift b root hq hp z label hl x,
    omegaHaarRealLift_tailTight b root hq hp z label hl x,ht⟩

end Rootless
end LocalStar
