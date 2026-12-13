import Rootless_Global.G504StableCylinderRecovery
import Rootless_Global.G232FiniteEdgeIntegral
import Rootless_Global.G391SelectedMeanSquareNull

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless
open Energy

def omegaFiniteGradientCylinderDepth (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) : TreeN :=
  omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) (mapL Prod.fst F)

def omegaFiniteGradientCylinderCode (q : TreeN) (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar) : OmegaFiniteCylinderCode q :=
  ⟨omegaFiniteGradientCylinderDepth root F,
    omegaCylinderLevelRestrict q _ (fun w => U (omegaSelectedWordNode TreeN.zero root w))⟩

theorem omegaFiniteGradientCylinder_edge_outside (q : TreeN) (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (w : Word (Child q)) (c : Child q)
    (hw : TreeN.PathLE (omegaFiniteGradientCylinderDepth root F) (Word.depth w)) :
    ¬ InL (omegaSelectedWordNode TreeN.zero root w,c.idx) F := by
  intro he
  have hm := inL_mapL Prod.fst he
  exact omegaRegularSectorNode_avoids_after root _ q (mapL Prod.fst F) hm w hw rfl

theorem omegaFiniteGradientCylinder_stable (q : TreeN) (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar)
    (hs : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    ∀ j w, Word.depth w = j+(omegaFiniteGradientCylinderCode q root F U).depth →
      U (omegaSelectedWordNode TreeN.zero root w) = omegaFiniteCylinderAt (omegaFiniteGradientCylinderCode q root F U) j w := by
  let d := omegaFiniteGradientCylinderDepth root F
  let f := fun w : Word (Child q) => U (omegaSelectedWordNode TreeN.zero root w)
  change ∀ j w, Word.depth w = j+d → f w =
    omegaCylinderLiftMany j (omegaCylinderLevelExtend q d (omegaCylinderLevelRestrict q d f)) w
  intro j
  induction j with
  | nil =>
    intro w hw
    exact (omegaCylinderLevelExtend_restrict_at q d f w hw).symm
  | cons x j ih =>
    cases x
    intro w hw
    cases w with
    | nil => cases hw
    | cons c w =>
      have hd : Word.depth w = j+d := congrArg (fun t : TreeN => match t with | [] => [] | _ :: r => r) hw
      have hle : TreeN.PathLE d (Word.depth w) := by
        rw [hd]
        exact TreeN.le_add_left d j
      have hz := hs _ (omegaFiniteGradientCylinder_edge_outside q root F w c hle)
      change f w + -f (c :: w) = 𝟘 at hz
      have he := (CRing.eq_of_add_neg_eq_zero hz).symm
      change f (c :: w) = omegaCylinderLiftMany j (omegaCylinderLevelExtend q d (omegaCylinderLevelRestrict q d f)) w
      exact he.trans (ih w hd)

theorem omegaFiniteGradientCylinder_trace (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (hs : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    OmegaRealCylinderTraceOf hq root (fun v => TreeR.ofQ (U v))
      (Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq (omegaFiniteGradientCylinderCode q root F U))) :=
  omegaRealTrace_of_stableCylinderCode hq root _ _ (fun j w hw =>
    congrArg TreeR.ofQ (omegaFiniteGradientCylinder_stable q root F U hs j w hw))

end Rootless
end LocalStar
