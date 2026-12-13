import Rootless_Global.G433CofinalHaarEnergyOrthogonality

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaHaarRebaseEdge (axis : TreeN) (root : OmegaNode axis) {q : TreeN}
    (u w : Word (Child q)) (c : Child q) :
    omegaSelectedPrimitiveEdge axis (omegaSelectedWordNode axis root u) w c =
      omegaSelectedPrimitiveEdge axis root (appL w u) c := by
  change (omegaSelectedWordNode axis (omegaSelectedWordNode axis root u) w,c.idx) =
    (omegaSelectedWordNode axis root (appL w u),c.idx)
  rw [omegaSelectedWordNode_appL axis root w u]

theorem omegaHaarRebaseEdge_cut_iff (axis : TreeN) (root : OmegaNode axis) {q : TreeN}
    (u w : Word (Child q)) (c : Child q) (n : TreeN) :
    InL (omegaSelectedPrimitiveEdge axis (omegaSelectedWordNode axis root u) w c)
      (omegaSectorEdgeCut axis root q (n+Word.depth u)) ↔ TreeN.PathLT (Word.depth w) n := by
  rw [omegaHaarRebaseEdge axis root u w c]
  constructor
  · intro h
    obtain ⟨v,d,hv,he⟩ := omegaSectorEdgeCut_member axis root q (n+Word.depth u) _ h
    have hw : appL w u = v := (omegaSelectedPrimitiveEdge_injective axis root (appL w u) v c d he).1
    have ht : TreeN.PathLT (Word.depth (appL w u)) (n+Word.depth u) := by
      rw [hw]
      exact hv
    rw [WordAlg.depth_appL] at ht
    apply TreeN.lt_of_add_lt_add_left (k := Word.depth u)
    rw [TreeN.add_comm (Word.depth u) (Word.depth w),TreeN.add_comm (Word.depth u) n]
    exact ht
  · intro h
    apply omegaSectorEdgeCut_contains
    rw [WordAlg.depth_appL]
    exact TreeN.add_lt_add_right (Word.depth u) h

theorem omegaHaarRebaseCut_subset (axis : TreeN) (root : OmegaNode axis) {q : TreeN}
    (u : Word (Child q)) (n : TreeN) (e : OmegaOrientedEdge axis)
    (h : InL e (omegaSectorEdgeCut axis (omegaSelectedWordNode axis root u) q n)) :
    InL e (omegaSectorEdgeCut axis root q (n+Word.depth u)) := by
  obtain ⟨w,c,hw,rfl⟩ := omegaSectorEdgeCut_member axis (omegaSelectedWordNode axis root u) q n e h
  exact (omegaHaarRebaseEdge_cut_iff axis root u w c n).mpr hw

theorem omegaShiftedHaarMode_common_cut_cover (b : TreeN) (root : OmegaNode TreeN.zero)
    (u : Word (Child (TreeN.succ b))) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ N, ∀ e, InL e F → omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root u) A) e ≠ 𝟘 →
      InL e (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) N) := by
  obtain ⟨n,hn⟩ := omegaShiftedHaarMode_finite_cover b (omegaSelectedWordNode TreeN.zero root u) A z label hl F
  exact ⟨n+Word.depth u,fun e he hz => omegaHaarRebaseCut_subset TreeN.zero root u n e (hn e he hz)⟩

theorem omegaShiftedHaarMode_nested_common_cut_cross_zero (b : TreeN) (root : OmegaNode TreeN.zero)
    (w u : Word (Child (TreeN.succ b))) (d : Child (TreeN.succ b))
    (A B : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => B c.idx) = 𝟘)
    (n : TreeN) :
    omegaFiniteCrossEnergy TreeN.zero
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) (n+Word.depth (appL (d::u) w)))
      (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root w) A)
      (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (appL (d::u) w)) B) = 𝟘 := by
  let t := appL (d::u) w
  let v := omegaSelectedWordNode TreeN.zero root t
  let x := omegaSelectedWordNode TreeN.zero root w
  let C := omegaSectorEdgeCut TreeN.zero v (TreeN.succ b) n
  let F := omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) (n+Word.depth t)
  let U := omegaShiftedHaarMode b x A
  let V := omegaShiftedHaarMode b v B
  change omegaFiniteCrossEnergy TreeN.zero F U V = 𝟘
  have hsub : ∀ e, InL e C → InL e F := fun e he => omegaHaarRebaseCut_subset TreeN.zero root t n e he
  have hz : ∀ e, InL e F → ¬ InL e C → omegaEdgeDrop TreeN.zero U e * omegaEdgeDrop TreeN.zero V e = 𝟘 := by
    intro e he hc
    letI : DecidableEq QStar := fun a b => LocalStar.decEqK a b
    have hv : omegaEdgeDrop TreeN.zero V e = 𝟘 := by
      by_cases h : omegaEdgeDrop TreeN.zero V e = 𝟘
      · exact h
      · obtain ⟨s,c,hs⟩ := omegaShiftedHaarMode_nonzero_selected b v B z label hl e.1 e.2 h
        have hs' : omegaSelectedPrimitiveEdge TreeN.zero v s c = e := hs
        have hm : InL (omegaSelectedPrimitiveEdge TreeN.zero v s c) F := by rw [hs']; exact he
        have hd := (omegaHaarRebaseEdge_cut_iff TreeN.zero root t s c n).mp hm
        apply False.elim
        apply hc
        rw [← hs']
        exact omegaSectorEdgeCut_contains TreeN.zero v (TreeN.succ b) n s c hd
    rw [hv,mul_zero]
  unfold omegaFiniteCrossEnergy
  rw [← sumL_sub_carrier (omegaSectorEdgeCut_nodup _ _ _ _) (omegaSectorEdgeCut_nodup _ _ _ _) hsub hz]
  change omegaFiniteCrossEnergy TreeN.zero C U V = 𝟘
  have hv : v = omegaSelectedWordNode TreeN.zero x (d::u) := omegaSelectedWordNode_appL TreeN.zero root (d::u) w
  change omegaFiniteCrossEnergy TreeN.zero (omegaSectorEdgeCut TreeN.zero v (TreeN.succ b) n)
    (omegaShiftedHaarMode b x A) (omegaShiftedHaarMode b v B) = 𝟘
  rw [hv]
  exact omegaShiftedHaarMode_nested_cut_cross_zero b n x A B z label hl u d hbal

theorem omegaShiftedHaarMode_nested_common_cut_cross_zero_of_depth (b : TreeN) (root : OmegaNode TreeN.zero)
    (w u : Word (Child (TreeN.succ b))) (d : Child (TreeN.succ b))
    (A B : TreeN → QStar) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => B c.idx) = 𝟘)
    (N : TreeN) (hN : TreeN.PathLE (Word.depth (appL (d::u) w)) N) :
    omegaFiniteCrossEnergy TreeN.zero (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) N)
      (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root w) A)
      (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (appL (d::u) w)) B) = 𝟘 := by
  obtain ⟨n,hn⟩ := TreeN.exists_of_le hN
  rw [hn,TreeN.add_comm (Word.depth (appL (d::u) w)) n]
  exact omegaShiftedHaarMode_nested_common_cut_cross_zero b root w u d A B z label hl hbal n

end Rootless
end LocalStar
