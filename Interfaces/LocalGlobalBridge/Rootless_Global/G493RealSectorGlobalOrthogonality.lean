import Rootless_Global.G492RealSectorFluxLimit

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealSectorOmittedEdge_zero (q : TreeN) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (E : TreeR QStar)
    (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q n)) E)
    (e : OmegaOrientedEdge TreeN.zero) (he : ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero root q n)) :
    omegaRealEdgeDrop U e = 𝟘 := by
  have h : omegaRealEdgeCost U e + E ≤ E := by
    apply omegaConverges_le_of_pointwise _ _ _ _
      (TreeR.converges_add (omegaRealConverges_constant (omegaRealEdgeCost U e)) hc) (omegaRealConverges_constant E)
    intro n
    exact hE (e :: omegaSectorEdgeCut TreeN.zero root q n) ⟨he n,omegaSectorEdgeCut_nodup TreeN.zero root q n⟩
  have hh := omegaReal_le_sub_of_add_le _ _ _ h
  rw [add_neg_cancel] at hh
  exact (omegaRealEdgeCost_eq_zero_iff_drop_eq_zero U e).mp (TreeR.le_antisymm hh (omegaRealEdgeCost_nonneg U e))

theorem omegaRealSectorIncomingRoot_zero (q : TreeN) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (E : TreeR QStar)
    (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q n)) E) :
    omegaRealIncomingDrop U root = 𝟘 := by
  apply omegaRealSectorOmittedEdge_zero q root U E hE hc
  intro n h
  obtain ⟨w,c,_,he⟩ := omegaSectorEdgeCut_member TreeN.zero root q n _ h
  have hv : omegaParent TreeN.zero root = omegaSelectedWordNode TreeN.zero root w := congrArg Prod.fst he
  have hp : OmegaInCone TreeN.zero root (omegaParent TreeN.zero root) := ⟨ArityEmbedding.wordOmega w,hv.symm⟩
  have hn := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
  rw [omegaStep_parent] at hn
  exact hn hp

theorem omegaRealSectorCutCross_null (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ b)) (hp : (𝟘 : QStar) < natCast (TreeN.succ b) + -𝟙)
    (U V : OmegaNode TreeN.zero → TreeR QStar) (E M : TreeR QStar)
    (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n)) E)
    (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b))
    (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M) (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ b) V) :
    TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) U V) 𝟘 := by
  have he : (fun n => omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) U V) =
      fun n => -omegaRealSectorBoundary (TreeN.succ b) root U V n := by
    funext n
    rw [omegaRealSector_cut_green b root U V hK n,omegaRealSectorIncomingRoot_zero _ root U E hE hc,zero_mul,zero_add]
  rw [he]
  have h := TreeR.converges_neg (omegaRealSectorBoundary_converges_zero _ hq hp root U V E M hE hc hM hn)
  rw [neg_zero] at h
  exact h

def omegaRealSectorCoverProbe (q : TreeN) (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (n : TreeN) : List (OmegaOrientedEdge TreeN.zero) :=
  appL (omegaSectorEdgeCut TreeN.zero root q n) (filterL (fun e => !memB e (omegaSectorEdgeCut TreeN.zero root q n)) F)

theorem omegaRealSectorCoverProbe_nodup (q : TreeN) (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (n : TreeN) : NodupL (omegaRealSectorCoverProbe q root F n) := by
  unfold omegaRealSectorCoverProbe
  apply nodup_appL_of_disj _ _ (omegaSectorEdgeCut_nodup TreeN.zero root q n) (nodup_filterL _ hF)
  intro e he hf
  have h := ((inL_filterL_iff _ e F).mp hf).2
  rw [memB_true he] at h
  cases h

theorem omegaRealSectorCoverProbe_contains (q : TreeN) (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (n : TreeN) (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    InL e (omegaRealSectorCoverProbe q root F n) := by
  unfold omegaRealSectorCoverProbe
  let C := omegaSectorEdgeCut TreeN.zero root q n
  cases hm : memB e C with
  | true => exact inL_appL_left _ ((memB_iff e C).mp hm)
  | false =>
    apply inL_appL_right
    apply (inL_filterL_iff _ e F).mpr
    refine ⟨he,?_⟩
    change (!memB e C) = true
    rw [hm] <;> rfl

theorem omegaRealSectorCoverProbe_contains_cut (q : TreeN) (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaSectorEdgeCut TreeN.zero root q n)) : InL e (omegaRealSectorCoverProbe q root F n) :=
  inL_appL_left _ he

theorem omegaRealSectorCoverProbe_cross_eventual (q : TreeN) (root : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → TreeR QStar) (E : TreeR QStar)
    (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q n)) E)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ N, ∀ n, TreeN.PathLE N n → omegaRealPrimitiveCross (omegaRealSectorCoverProbe q root F n) U V =
      omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root q n) U V := by
  let N := omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) (mapL Prod.fst F)
  refine ⟨N,?_⟩
  intro n hn
  let C := omegaSectorEdgeCut TreeN.zero root q n
  let D := filterL (fun e => !memB e C) F
  have hz : ∀ e, InL e D → omegaRealEdgeDrop U e = 𝟘 := by
    intro e he
    have h := (inL_filterL_iff (fun e => !memB e C) e F).mp he
    have hout : ¬ InL e C := by
      intro hm
      rw [memB_true hm] at h
      cases h.2
    apply omegaRealSectorOmittedEdge_zero q root U E hE hc e
    intro m hm
    obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero root q m e hm
    have hd : TreeN.PathLT (Word.depth w) n := by
      cases TreeN.le_or_lt n (Word.depth w) with
      | inl hdepth =>
        have hav := omegaRegularSectorNode_avoids_after root e.1 q (mapL Prod.fst F) (inL_mapL Prod.fst h.1) w (TreeN.le_trans hn hdepth)
        exact (hav (congrArg Prod.fst hw).symm).elim
      | inr hlt => exact hlt
    apply hout
    rw [hw]
    exact omegaSectorEdgeCut_contains TreeN.zero root q n w c hd
  change SComplex.sumRL (appL C D) _ = _
  rw [SComplex.sumRL_appL]
  change omegaRealPrimitiveCross C U V + SComplex.sumRL D (fun e => omegaRealEdgeDrop U e * omegaRealEdgeDrop V e) = _
  have he : SComplex.sumRL D (fun e => omegaRealEdgeDrop U e * omegaRealEdgeDrop V e) = 𝟘 := by
    apply SComplex.sumRL_eq_zero
    intro e he
    rw [hz e he,zero_mul]
  rw [he,add_zero]

end Rootless
end LocalStar
