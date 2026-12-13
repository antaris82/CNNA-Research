import Rootless_Global.G546HaarTrackedEnergyCompletion
import Rootless_Global.G514LocatedEnergyPrimitiveTrace
import LocalStar.ScalarSearch

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

private def r26EdgeAt (d : OmegaOrientedEdge TreeN.zero) : List (OmegaOrientedEdge TreeN.zero) → TreeN → OmegaOrientedEdge TreeN.zero
  | [], _ => d
  | e :: _, [] => e
  | _ :: es, _ :: n => r26EdgeAt d es n

private theorem r26EdgeAt_surj (d e : OmegaOrientedEdge TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (he : InL e F) : ∃ n, r26EdgeAt d F n = e := by
  induction F with
  | nil => exact he.elim
  | cons f F ih =>
    cases he with
    | inl h => exact ⟨TreeN.zero, h.symm⟩
    | inr h =>
      obtain ⟨n, hn⟩ := ih h
      exact ⟨TreeN.succ n, hn⟩

def r26EdgeDecode (n : TreeN) : OmegaOrientedEdge TreeN.zero :=
  r26EdgeAt (OmegaNode.spine TreeZ.zeroZ, TreeN.zero)
    (omegaEdgeExhaustion (Scalar.pairDec n).1) (Scalar.pairDec n).2

theorem r26EdgeDecode_surj (e : OmegaOrientedEdge TreeN.zero) : ∃ n, r26EdgeDecode n = e := by
  obtain ⟨k,hk⟩ := omegaEdgeExhaustion_covers e
  obtain ⟨j,hj⟩ := r26EdgeAt_surj (OmegaNode.spine TreeZ.zeroZ, TreeN.zero) e (omegaEdgeExhaustion k) hk
  obtain ⟨n,hn⟩ := Scalar.pairDec_surj k j
  refine ⟨n,?_⟩
  unfold r26EdgeDecode
  rw [hn]
  exact hj

def r26EdgeIndex (e : OmegaOrientedEdge TreeN.zero) : TreeN :=
  omegaBooleanSearch_first (fun n => decide (r26EdgeDecode n = e)) (by
    obtain ⟨n,hn⟩ := r26EdgeDecode_surj e
    exact ⟨n,decide_eq_true hn⟩)

theorem r26EdgeDecode_index (e : OmegaOrientedEdge TreeN.zero) : r26EdgeDecode (r26EdgeIndex e) = e := by
  apply of_decide_eq_true
  exact omegaBooleanSearch_first_true (fun n => decide (r26EdgeDecode n = e)) _

def r26EdgeNaming (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) : Prop :=
  ∃ names : OmegaOrientedEdge TreeN.zero → CSeq QStar, ∀ e, TreeR.mkR (names e) = g e

theorem r26EdgeNaming_iff_sequenceLifting :
    (∀ g : OmegaOrientedEdge TreeN.zero → TreeR QStar, r26EdgeNaming g) ↔ TreeR.SequenceLifting QStar := by
  constructor
  · intro h f
    obtain ⟨names,hs⟩ := h (fun e => f e.2)
    exact ⟨fun n => names (OmegaNode.spine TreeZ.zeroZ,n), fun n => hs (OmegaNode.spine TreeZ.zeroZ,n)⟩
  · intro h g
    obtain ⟨names,hs⟩ := h (fun n => g (r26EdgeDecode n))
    refine ⟨fun e => names (r26EdgeIndex e),fun e => ?_⟩
    exact (hs (r26EdgeIndex e)).trans (congrArg g (r26EdgeDecode_index e))

def r26HaarRepresentable (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) : Prop :=
  ∃ A : OmegaHaarNamedEnergyCompletion p, omegaHaarNamedEnergyCompletion_pinned p A = U

theorem r26HaarRepresentable_iff_names_sup (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    r26HaarRepresentable p U ↔
      r26EdgeNaming (omegaRealEdgeDrop U.potential) ∧
      Nonempty (TreeR.SupData (OmegaRealSampleEnergySet U.potential)) := by
  constructor
  · rintro ⟨A,hA⟩
    induction A using Quotient.ind with
    | _ B =>
      change omegaHaarNamedEnergyLimit p B = U at hA
      rw [← hA]
      exact ⟨⟨omegaHaarNamedEnergyLimit_edgeName p B,omegaHaarNamedEnergyLimit_edgeName_rep p B⟩,
        ⟨omegaPrimitiveTruncation_supData p _ (omegaHaarNamedEnergyLimit_truncation p B)⟩⟩
  · rintro ⟨⟨names,hn⟩,hs⟩
    exact (omegaHaarNamedEnergyCompletion_range p U).mpr
      ((omegaPrimitiveSupData_iff_truncationData_of_names p U.potential names hn).mp hs)

theorem r26HaarRepresentable_iff_names_locatedTail (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    r26HaarRepresentable p U ↔ r26EdgeNaming (omegaRealEdgeDrop U.potential) ∧
      (∃ E : TreeR QStar, TreeR.IsLUB (OmegaRealSampleEnergySet U.potential) E) ∧ OmegaRealTailTight U.potential := by
  constructor
  · intro h
    obtain ⟨hn,⟨D⟩⟩ := (r26HaarRepresentable_iff_names_sup p U).mp h
    exact ⟨hn,⟨D.sup,D.isLUB⟩,omegaRealEnergyNearProbes_tailTight U.potential D.sup
      (fun F hF => D.isLUB.1 _ ⟨F,hF,rfl⟩) (omegaRealEnergyNearProbes_of_supData U.potential D)⟩
  · rintro ⟨⟨names,hn⟩,⟨E,hE⟩,ht⟩
    exact (omegaHaarNamedEnergyCompletion_range p U).mpr
      (omegaPrimitiveLocatedEnergy_truncationData p U.potential names hn E hE ht)

theorem r26TailTight_exhaustion (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaRealTailTight U ↔ ∀ k, ∃ n, OmegaRealPrimitiveExteriorBound U (omegaEdgeExhaustion n) (eps k) := by
  constructor
  · intro h k
    obtain ⟨F,_,ht⟩ := h k
    obtain ⟨n,hn⟩ := omegaEdgeExhaustion_finite_cover F
    exact ⟨n,omegaRealExteriorBound_cover U F (omegaEdgeExhaustion n) hn (eps k) ht⟩
  · intro h k
    obtain ⟨n,hn⟩ := h k
    exact ⟨omegaEdgeExhaustion n,omegaEdgeExhaustion_nodup n,hn⟩

theorem r26HaarRepresentable_of_choice (hc : TreeR.ChoiceNN) (p : OmegaNode TreeN.zero)
    (U : OmegaPinnedRealEnergyCarrier p) (hn : r26EdgeNaming (omegaRealEdgeDrop U.potential))
    (ht : OmegaRealTailTight U.potential) : r26HaarRepresentable p U := by
  obtain ⟨names,hname⟩ := hn
  obtain ⟨m,hm⟩ := hc _ ((r26TailTight_exhaustion U.potential).mp ht)
  apply (omegaHaarNamedEnergyCompletion_range p U).mpr
  refine ⟨{ cuts := fun k => omegaEdgeExhaustion (m (TreeN.succ (k+k)))
            nodup := fun k => omegaEdgeExhaustion_nodup _
            tail := fun k => hm (TreeN.succ (k+k))
            anchorName := constSeq 𝟘
            anchorValue := by
              change TreeR.ofQ (𝟘 : QStar) = U.potential p
              rw [TreeR.ofQ_zero,U.gauge]
            edgeNames := fun _ => names
            edgeValues := fun _ e _ => hname e }⟩

theorem r26HaarRepresentable_iff_tail_of_choice_lifting (hc : TreeR.ChoiceNN) (hl : TreeR.SequenceLifting QStar)
    (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    r26HaarRepresentable p U ↔ OmegaRealTailTight U.potential := by
  constructor
  · intro h
    exact ((r26HaarRepresentable_iff_names_locatedTail p U).mp h).2.2
  · intro h
    exact r26HaarRepresentable_of_choice hc p U
      ((r26EdgeNaming_iff_sequenceLifting.mpr hl) (omegaRealEdgeDrop U.potential)) h

theorem r26HaarRepresentable_unique (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (ha : omegaHaarNamedEnergyCompletion_pinned p A = U)
    (hb : omegaHaarNamedEnergyCompletion_pinned p B = U) : A = B :=
  omegaHaarNamedEnergyCompletion_pinned_injective p (ha.trans hb.symm)

theorem r26TailTight_energy_exists_of_choice_lifting (hc : TreeR.ChoiceNN) (hl : TreeR.SequenceLifting QStar)
    (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) (ht : OmegaRealTailTight U.potential) :
    ∃ E : TreeR QStar, TreeR.IsLUB (OmegaRealSampleEnergySet U.potential) E := by
  have h := (r26HaarRepresentable_iff_tail_of_choice_lifting hc hl p U).mpr ht
  exact ((r26HaarRepresentable_iff_names_locatedTail p U).mp h).2.1

end Rootless
end LocalStar
