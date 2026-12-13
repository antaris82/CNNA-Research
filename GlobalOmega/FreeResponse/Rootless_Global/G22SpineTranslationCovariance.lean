import Rootless_Global.G0dPrimitiveTranslation
import Rootless_Global.G0uPrimitiveResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- Spine shifts act on the primitive omega graph before any chart choice.

-- Injective maps preserve duplicate-freeness. Same proof as
-- `LocalStar.nodup_mapL_inj` (LocalStar.Embedding), which GlobalOmega may not import.
theorem omegaNodup_mapL_inj {α β : Type} (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) :
    (l : List α) → NodupL l → NodupL (mapL f l)
  | [], _ => trivial
  | x :: l, h => by
    refine ⟨fun hx => ?_, omegaNodup_mapL_inj f hf l h.2⟩
    obtain ⟨y, hy, e⟩ := inL_mapL_inv hx
    rw [hf x y e] at h
    exact h.1 hy

def omegaTranslateEdge (axis : TreeN) (t : TreeZ)
    (e : OmegaOrientedEdge axis) : OmegaOrientedEdge axis :=
  (omegaTranslate axis t e.1, e.2)

def omegaTranslatePullback (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar) : OmegaNode axis → QStar :=
  fun v => U (omegaTranslate axis t v)

theorem omegaTranslate_rightInverse (axis : TreeN) (t : TreeZ)
    (v : OmegaNode axis) :
    omegaTranslate axis t (omegaTranslate axis (-t) v) = v := by
  cases v with
  | spine z =>
      change OmegaNode.spine ((z + -t) + t) = OmegaNode.spine z
      rw [omegaTranslate_cancel_base_left]
  | side z c hc w =>
      change OmegaNode.side ((z + -t) + t) c hc w =
        OmegaNode.side z c hc w
      rw [omegaTranslate_cancel_base_left]

theorem omegaTranslateEdge_injective (axis : TreeN) (t : TreeZ) :
    Function.Injective (omegaTranslateEdge axis t) := by
  intro e f hef
  obtain ⟨v, c⟩ := e
  obtain ⟨w, d⟩ := f
  have hv : omegaTranslate axis t v = omegaTranslate axis t w :=
    congrArg Prod.fst hef
  have hc : c = d := congrArg Prod.snd hef
  have hv' := omegaTranslate_injective axis t hv
  cases hv'
  cases hc
  rfl

theorem omegaEdgeDrop_translatePullback (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis) :
    omegaEdgeDrop axis (omegaTranslatePullback axis t U) e =
      omegaEdgeDrop axis U (omegaTranslateEdge axis t e) := by
  obtain ⟨v, c⟩ := e
  unfold omegaEdgeDrop omegaOutFlux omegaTranslatePullback omegaTranslateEdge
  rw [omegaTranslate_step]

theorem omegaEdgeCost_translatePullback (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis) :
    omegaEdgeCost axis (omegaTranslatePullback axis t U) e =
      omegaEdgeCost axis U (omegaTranslateEdge axis t e) := by
  unfold omegaEdgeCost
  rw [omegaEdgeDrop_translatePullback]

theorem omegaEnergyOn_translatePullback (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar) (F : List (OmegaOrientedEdge axis)) :
    omegaEnergyOn axis (omegaTranslatePullback axis t U) F =
      omegaEnergyOn axis U (mapL (omegaTranslateEdge axis t) F) := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaEdgeCost axis (omegaTranslatePullback axis t U) e +
        omegaEnergyOn axis (omegaTranslatePullback axis t U) es =
        omegaEdgeCost axis U (omegaTranslateEdge axis t e) +
          omegaEnergyOn axis U (mapL (omegaTranslateEdge axis t) es)
      rw [omegaEdgeCost_translatePullback, ih]

theorem omegaEnergyBound_translatePullback (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar) (M : QStar)
    (hU : omegaEnergyBound axis U M) :
    omegaEnergyBound axis (omegaTranslatePullback axis t U) M := by
  intro F hF
  rw [omegaEnergyOn_translatePullback]
  exact hU (mapL (omegaTranslateEdge axis t) F)
    (omegaNodup_mapL_inj (omegaTranslateEdge axis t)
      (omegaTranslateEdge_injective axis t) F hF)

theorem omegaBoundedEnergy_translatePullback (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar)
    (hU : omegaBoundedEnergy axis U) :
    omegaBoundedEnergy axis (omegaTranslatePullback axis t U) := by
  obtain ⟨M, hM⟩ := hU
  exact ⟨M, omegaEnergyBound_translatePullback axis t U M hM⟩

theorem omegaFiniteFreeResponse_translatePullback (t : TreeZ)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    OmegaFiniteFreeResponse
      (mapL (omegaTranslate TreeN.zero (-t)) vs)
      (omegaTranslatePullback TreeN.zero t g)
      (omegaTranslatePullback TreeN.zero t U) E := by
  constructor
  · intro w hw
    obtain ⟨z, hz, he⟩ := inL_mapL_inv hw
    rw [he]
    change U (omegaTranslate TreeN.zero t (omegaTranslate TreeN.zero (-t) z)) =
      g (omegaTranslate TreeN.zero t (omegaTranslate TreeN.zero (-t) z))
    rw [omegaTranslate_rightInverse]
    exact hU.1 z hz
  · constructor
    · exact omegaEnergyBound_translatePullback TreeN.zero t U E hU.2.1
    · intro V M hV hM
      have hV' : ∀ z, InL z vs →
          omegaTranslatePullback TreeN.zero (-t) V z = g z := by
        intro z hz
        have hz' : InL (omegaTranslate TreeN.zero (-t) z)
            (mapL (omegaTranslate TreeN.zero (-t)) vs) :=
          inL_mapL (omegaTranslate TreeN.zero (-t)) hz
        have hv := hV _ hz'
        change V (omegaTranslate TreeN.zero (-t) z) =
          g (omegaTranslate TreeN.zero t (omegaTranslate TreeN.zero (-t) z)) at hv
        rw [omegaTranslate_rightInverse] at hv
        exact hv
      exact hU.2.2
        (omegaTranslatePullback TreeN.zero (-t) V) M hV'
        (omegaEnergyBound_translatePullback TreeN.zero (-t) V M hM)

end Rootless
end LocalStar
