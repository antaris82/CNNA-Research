import Rootless_Global.G596MarkedShellProjector
import Rootless_Global.G581HaarReflectionTwistedPair
import Rootless_Global.G543HaarFiniteRationalStageSearch
import Rootless_Global.G0j16IntrinsicAdditivity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r178ShiftQ (U : OmegaNode TreeN.zero → QStar) (v : OmegaNode TreeN.zero) : OmegaNode TreeN.zero → QStar :=
  fun w => U w + -U v

theorem r178ShiftQ_drop (U : OmegaNode TreeN.zero → QStar) (v : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (r178ShiftQ U v) e = omegaEdgeDrop TreeN.zero U e := by
  change (U e.1 + -U v) + -(U (omegaStep TreeN.zero e.1 e.2) + -U v) = _
  exact CRing.add_sub_add_right _ _ _

theorem r178FiniteRebase_potential (p v : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (U : OmegaNode TreeN.zero → QStar) (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p (r163FiniteRationalCompletion p F hF U hU)) v).potential =
      fun w => TreeR.ofQ (r178ShiftQ U v w) := by
  have h : omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p (r163FiniteRationalCompletion p F hF U hU)) v =
      r163FiniteRationalCarrier v F U hU := by
    apply omegaPinnedRealRebase_eq_of_edgeDrops
    intro e
    rw [r163FiniteRationalCompletion_drop,r163FiniteRationalCarrier_drop]
  rw [h]
  funext w
  change TreeR.ofQ (U w) + -TreeR.ofQ (U v) = TreeR.ofQ (U w + -U v)
  rw [TreeR.ofQ_add,TreeR.ofQ_neg]

theorem r178FiniteSector_stage (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    omegaHaarCompletion_sectorStage p a (r163FiniteRationalCompletion p F hF U hU) =
      (omegaHaarFiniteRationalNamed a.root a.b F (r178ShiftQ U a.root)).stage := by
  have h := omegaHaarCompletion_sectorStage_trace p a (r163FiniteRationalCompletion p F hF U hU)
  rw [r178FiniteRebase_potential] at h
  exact omegaHaarStageTrace_unique a _ _ _ h
    (omegaHaarFiniteRationalNamed_trace a.root a.b F (r178ShiftQ U a.root) (fun e he => (r178ShiftQ_drop U a.root e).trans (hU e he)))

def r178SectorEnergyQ (a : OmegaHaarAnchorIndex) (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar) : QStar :=
  let f := omegaHaarFiniteRationalCode a.root a.b F (r178ShiftQ U a.root)
  omegaHaarFiniteEnergyPair f f

theorem r178FiniteSector_energy (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a (r163FiniteRationalCompletion p F hF U hU)) =
      TreeR.ofQ (r178SectorEnergyQ a F U) := by
  rw [omegaHaarCompletion_reminimize_energy,r178FiniteSector_stage]
  exact omegaHaarFiniteRationalNamed_energy a.root a.b F (r178ShiftQ U a.root)

theorem r178Sector_pair_projected (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A (omegaHaarCompletion_reminimize p a B) =
      omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_reminimize p a B) := by
  have h := omegaHaarCompletion_reminimize_selfAdjoint p a A (omegaHaarCompletion_reminimize p a B)
  rw [omegaHaarCompletion_reminimize_idem] at h
  exact h.symm

theorem r178Sector_twist_pair (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (A B : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a A B = omegaRealTwo * omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a A)
      (omegaHaarCompletion_reminimize p a B) + -omegaHaarCompletion_pair p A B := by
  unfold r161TwistedPair
  rw [omegaHaarCompletion_pair_reflection_right,r178Sector_pair_projected]

theorem r178FiniteSum_support (F : List (OmegaOrientedEdge TreeN.zero)) (U V : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (hV : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero V e = 𝟘) :
    ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero (fun w => U w + V w) e = 𝟘 := by
  intro e he
  rw [omegaEdgeDrop_add_potentials,hU e he,hV e he,zero_add]

theorem r178FiniteSum_completion (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U V : OmegaNode TreeN.zero → QStar) (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (hV : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero V e = 𝟘) :
    omegaHaarCompletion_add p (r163FiniteRationalCompletion p F hF U hU) (r163FiniteRationalCompletion p F hF V hV) =
      r163FiniteRationalCompletion p F hF (fun w => U w + V w) (r178FiniteSum_support F U V hU hV) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  rw [omegaHaarCompletion_add_pinned]
  change omegaRealEdgeDrop (fun w => (omegaHaarNamedEnergyCompletion_pinned p (r163FiniteRationalCompletion p F hF U hU)).potential w +
    (omegaHaarNamedEnergyCompletion_pinned p (r163FiniteRationalCompletion p F hF V hV)).potential w) e = _
  rw [omegaRealEdgeDrop_add,r163FiniteRationalCompletion_drop,r163FiniteRationalCompletion_drop,r163FiniteRationalCompletion_drop,
    omegaEdgeDrop_add_potentials,TreeR.ofQ_add]

def r178SectorPolarQ (a : OmegaHaarAnchorIndex) (F : List (OmegaOrientedEdge TreeN.zero)) (U V : OmegaNode TreeN.zero → QStar) : QStar :=
  (r178SectorEnergyQ a F (fun w => U w + V w) + -r178SectorEnergyQ a F U) + -r178SectorEnergyQ a F V

theorem r178FiniteSector_pair (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (U V : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (hV : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero V e = 𝟘) :
    omegaHaarCompletion_pair p (r163FiniteRationalCompletion p F hF U hU)
      (omegaHaarCompletion_reminimize p a (r163FiniteRationalCompletion p F hF V hV)) =
      TreeR.ofQ (omegaHalfQ * r178SectorPolarQ a F U V) := by
  rw [r178Sector_pair_projected]
  unfold omegaHaarCompletion_pair
  rw [← omegaHaarCompletion_reminimize_add,r178FiniteSum_completion,
    r178FiniteSector_energy,r178FiniteSector_energy,r178FiniteSector_energy]
  unfold r178SectorPolarQ
  rw [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_neg]

theorem r178FiniteSector_twist (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (U V : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (hV : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero V e = 𝟘) :
    r161TwistedPair p a (r163FiniteRationalCompletion p F hF U hU) (r163FiniteRationalCompletion p F hF V hV) =
      TreeR.ofQ (r178SectorPolarQ a F U V) +
        -omegaHaarCompletion_pair p (r163FiniteRationalCompletion p F hF U hU) (r163FiniteRationalCompletion p F hF V hV) := by
  unfold r161TwistedPair
  rw [omegaHaarCompletion_pair_reflection_right,r178FiniteSector_pair,omegaRealTwo_mul_eq_add,← TreeR.ofQ_add,omegaHalfQ_add]

end Rootless
end LocalStar
