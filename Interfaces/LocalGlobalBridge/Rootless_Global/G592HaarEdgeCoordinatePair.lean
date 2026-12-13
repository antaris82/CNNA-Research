import Rootless_Global.G591HaarFiniteGradientRealization
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r163Completion_pair_singleEdge (p : OmegaNode TreeN.zero)
    (U V : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero)
    (h : ∀ f, f ≠ e → omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U).potential f *
      omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p V).potential f = 𝟘) :
    omegaHaarCompletion_pair p U V = omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U).potential e *
      omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p V).potential e := by
  let A := (omegaHaarNamedEnergyCompletion_pinned p U).potential
  let B := (omegaHaarNamedEnergyCompletion_pinned p V).potential
  let g : OmegaOrientedEdge TreeN.zero → TreeR QStar := fun f => omegaRealEdgeDrop A f * omegaRealEdgeDrop B f
  obtain ⟨N,hN⟩ := omegaEdgeExhaustion_covers e
  have hs : ∀ n, TreeN.PathLE N n → omegaRealPrimitiveCross (omegaEdgeExhaustion n) A B = g e := by
    intro n hn
    have he := omegaEdgeExhaustion_nested N n hn e hN
    unfold omegaRealPrimitiveCross
    change SComplex.sumRL (omegaEdgeExhaustion n) g = g e
    have ht : SComplex.sumRL [e] g = SComplex.sumRL (omegaEdgeExhaustion n) g :=
      SComplex.sumRL_sub_carrier (show NodupL [e] from ⟨fun h => h.elim,trivial⟩) (omegaEdgeExhaustion_nodup n)
        (fun f hf => by cases hf with | inl hfe => cases hfe; exact he | inr hf0 => exact hf0.elim)
        (fun f _ hf => h f (fun hh => hf (Or.inl hh)))
    rw [SComplex.sumRL_single] at ht
    exact ht.symm
  have hc : TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) A B) (g e) := by
    intro k
    refine ⟨N,fun n hn => ?_⟩
    change TreeR.RClose (omegaRealPrimitiveCross (omegaEdgeExhaustion n) A B) (g e) (eps k)
    rw [hs n hn]
    exact TreeR.rclose_self (g e) (eps (K := QStar) k) (eps_nonneg (K := QStar) k)
  exact TreeR.limit_unique (omegaHaarCompletion_pair_converges p U V) hc

theorem r163Completion_pair_overlap (p : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion p)
    (F G : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero)
    (hF : ∀ f, ¬ InL f F → omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U).potential f = 𝟘)
    (hG : ∀ f, ¬ InL f G → omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p V).potential f = 𝟘)
    (hFG : ∀ f, InL f F → InL f G → f = e) :
    omegaHaarCompletion_pair p U V = omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U).potential e *
      omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p V).potential e := by
  apply r163Completion_pair_singleEdge
  intro f hf
  cases h1 : memB f F with
  | false => rw [hF f ((memB_false_iff f F).mp h1),zero_mul]
  | true =>
    cases h2 : memB f G with
    | false => rw [hG f ((memB_false_iff f G).mp h2),mul_zero]
    | true => exact (hf (hFG f ((memB_iff f F).mp h1) ((memB_iff f G).mp h2))).elim

def r163EdgeUnit (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) : OmegaHaarNamedEnergyCompletion p :=
  r163CutCompletion p [(e,-(𝟙 : QStar))] (by change NodupL [e]; exact ⟨fun h => h.elim,trivial⟩)

theorem r163EdgeUnit_drop_self (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (r163EdgeUnit p e)).potential e = 𝟙 := by
  unfold r163EdgeUnit
  rw [r163CutCompletion_signedDrop p [(e,-(𝟙 : QStar))] _ e (-(𝟙 : QStar)) (Or.inl rfl),neg_neg,TreeR.ofQ_one]

theorem r163EdgeUnit_drop_other (p : OmegaNode TreeN.zero) (e f : OmegaOrientedEdge TreeN.zero) (hf : f ≠ e) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (r163EdgeUnit p e)).potential f = 𝟘 := by
  unfold r163EdgeUnit
  apply r163CutCompletion_exterior
  intro h
  change InL f [e] at h
  cases h with
  | inl hfe => exact hf hfe
  | inr h0 => exact h0.elim

theorem r163EdgeUnit_pair (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero) :
    omegaHaarCompletion_pair p U (r163EdgeUnit p e) = omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U).potential e := by
  rw [r163Completion_pair_singleEdge p U (r163EdgeUnit p e) e (fun f hf => by rw [r163EdgeUnit_drop_other p e f hf,mul_zero]),r163EdgeUnit_drop_self,mul_one]

theorem r163EdgeUnit_pair_self (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    omegaHaarCompletion_pair p (r163EdgeUnit p e) (r163EdgeUnit p e) = 𝟙 := by
  rw [r163EdgeUnit_pair,r163EdgeUnit_drop_self]

theorem r163EdgeUnit_pair_distinct (p : OmegaNode TreeN.zero) (e f : OmegaOrientedEdge TreeN.zero) (hf : f ≠ e) :
    omegaHaarCompletion_pair p (r163EdgeUnit p e) (r163EdgeUnit p f) = 𝟘 := by
  rw [r163EdgeUnit_pair,r163EdgeUnit_drop_other p e f hf]

end Rootless
end LocalStar
