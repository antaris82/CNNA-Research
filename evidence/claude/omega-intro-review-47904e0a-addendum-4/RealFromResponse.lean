import Rootless_Global.G284IrrationalEnergyElement
import Rootless_Global.G289OneEdgeCompletion
import Rootless_Global.G314TrackedRepresentativeKernel

/-! Claude: check lemmas for the preface review. Not a candidate. -/
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.IntroReview

theorem oneEdge_injective (v : OmegaNode TreeN.zero) (c : TreeN) (α β : TreeR QStar)
    (h : omegaOneEdgeReal v c α = omegaOneEdgeReal v c β) : α = β := by
  have hh := congrArg (fun X : OmegaPinnedRealEnergyCarrier v => omegaRealEdgeDrop X.potential (v, c)) h
  change omegaRealEdgeDrop (omegaOneEdgeReal v c α).potential (v, c) =
    omegaRealEdgeDrop (omegaOneEdgeReal v c β).potential (v, c) at hh
  rw [omegaOneEdgeReal_drop, omegaOneEdgeReal_drop] at hh
  exact (neg_neg α).symm.trans ((congrArg (fun t => -t) hh).trans (neg_neg β))

/-- Two rational Cauchy data name the same real iff the rational one-edge potentials on Ω that
they generate become indistinguishable in energy. -/
theorem same_real_iff_same_response (v : OmegaNode TreeN.zero) (c : TreeN) (s t : TOField.CSeq QStar) :
    TreeR.mkR s = TreeR.mkR t ↔
      OmegaTrackedPairEquivalent (omegaOneEdgeCSeqTracked v c s) (omegaOneEdgeCSeqTracked v c t) v := by
  rw [omegaTrackedPairEquivalent_iff_limit_eq, omegaOneEdgeCSeqTracked_limit, omegaOneEdgeCSeqTracked_limit]
  exact ⟨fun h => by rw [h], oneEdge_injective v c _ _⟩

/-- `TreeR` embeds in the energy completion of rational potentials on Ω, one edge sufficing. -/
def realAsResponse (v : OmegaNode TreeN.zero) (c : TreeN) : TreeR QStar → OmegaTrackedEnergyQuotient v :=
  Quot.lift (fun s => Quot.mk _ (omegaOneEdgeCSeqTracked v c s))
    (fun s t h => Quot.sound ((same_real_iff_same_response v c s t).mp (Quot.sound h)))

theorem realAsResponse_limit (v : OmegaNode TreeN.zero) (c : TreeN) (α : TreeR QStar) :
    omegaTrackedEnergyQuotientLimit v (realAsResponse v c α) = omegaOneEdgeReal v c α := by
  induction α using TreeR.ind_mkR with
  | _ s => exact omegaOneEdgeCSeqTracked_limit v c s

theorem realAsResponse_injective (v : OmegaNode TreeN.zero) (c : TreeN) (α β : TreeR QStar)
    (h : realAsResponse v c α = realAsResponse v c β) : α = β := by
  apply oneEdge_injective v c
  rw [← realAsResponse_limit, ← realAsResponse_limit, h]

end LocalStar.Rootless.IntroReview
open LocalStar.Rootless
#print axioms IntroReview.same_real_iff_same_response
#print axioms IntroReview.realAsResponse_limit
#print axioms IntroReview.realAsResponse_injective
#print axioms omegaSqrtFiveEdge_not_certifiedLimit
