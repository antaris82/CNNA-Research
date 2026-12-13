import Rootless_Global.G408RealSharpNullCapacity
import Rootless_Global.G396RealExteriorAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealSectorWindow_after_tail_budget (q : TreeN) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (A : List (OmegaOrientedEdge TreeN.zero)) (M : QStar)
    (hA : OmegaRealPrimitiveExteriorBound U A M) (u : Word (Child q))
    (hu : TreeN.PathLE (omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) (mapL Prod.fst A)) (Word.depth u))
    (k : TreeN) :
    omegaRealEnergyOn U (omegaSectorWindowEdges q TreeN.zero (omegaSelectedWordNode TreeN.zero root u) TreeN.zero k) ≤ TreeR.ofQ M := by
  let F := omegaSectorWindowEdges q TreeN.zero (omegaSelectedWordNode TreeN.zero root u) TreeN.zero k
  have he : omegaRealEnergyOn U F = SComplex.sumRL F (omegaRealPrimitiveExteriorCost U A) := by
    unfold omegaRealEnergyOn
    apply SComplex.sumRL_congr
    intro e he
    unfold omegaRealPrimitiveExteriorCost
    rw [ite_eq_right (by intro hm; exact omegaSectorWindow_after_cover q root A u hu k e he ((memB_iff e A).mp hm))]
  rw [he]
  exact hA F (omegaSectorWindowEdges_nodup q TreeN.zero _ TreeN.zero k)

theorem omegaSelectedRealNull_uniform (root : OmegaNode TreeN.zero) (b : TreeN)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ b) + -𝟙)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hnull : OmegaSelectedRealMeanSquareNull root (TreeN.succ b) U)
    (htail : OmegaRealTailTight U) :
    ∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
      (∀ v, InL v S → OmegaSelectedDescendant root (omegaSelectedChildIndices b) v) ∧
      ∀ v, OmegaSelectedDescendant root (omegaSelectedChildIndices b) v →
        ¬ InL v S → TreeR.RClose (U v) 𝟘 (eps k) := by
  intro k
  let q := TreeN.succ b
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ b)
  let C : QStar := inv (natCast q + -𝟙)
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps C (le_of_lt (inv_pos hp)) (k+k)
  obtain ⟨A,_,hA⟩ := htail j
  let N := omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) (mapL Prod.fst A)
  let S := mapL Prod.fst (omegaSectorEdgeCut TreeN.zero root q N)
  refine ⟨S,?_,?_⟩
  · intro v hv
    obtain ⟨e,he,hve⟩ := inL_mapL_inv hv
    obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero root q N e he
    rw [hve,hw]
    exact omegaRegularSectorNode_selected root b w
  · intro v hv hout
    obtain ⟨w,hw⟩ := omegaRegularSectorNode_selected_image root b v hv
    have hd : TreeN.PathLE N (Word.depth w) := by
      apply TreeN.le_of_not_lt
      intro hlt
      have hin := omegaSectorEdgeCut_contains TreeN.zero root q N w (Child.last UnitChild.only b) hlt
      apply hout
      rw [← hw]
      exact inL_mapL Prod.fst hin
    have hn := omegaSelectedRealMeanSquareNull_local root q hq U hnull w
    have hb := omegaRealNull_root_square_budget q hq hp (omegaSelectedWordNode TreeN.zero root w)
      U hn (eps j) (eps_nonneg j) (omegaRealSectorWindow_after_tail_budget q root U A (eps j) hA w hd)
    rw [hw] at hb
    exact omegaReal_square_close_zero _ k (TreeR.le_trans hb (TreeR.ofQ_le_ofQ hj))

theorem omegaSelectedRealNull_dense (root : OmegaNode TreeN.zero) (b : TreeN)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ b) + -𝟙)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaRealSelectedSideConstant root (omegaSelectedChildIndices b) U)
    (htail : OmegaRealTailTight U)
    (hnull : OmegaSelectedRealMeanSquareNull root (TreeN.succ b) U) :
    OmegaSelectedRealDense root (omegaSelectedChildIndices b) U :=
  omegaRealSelected_rational_dense root (omegaSelectedChildIndices b) (omegaSelectedChildIndices_nodup b) U
    hout hside (omegaSelectedRealNull_uniform root b hp U hnull htail) htail

theorem omegaSelectedRealNull_iff_dense (root anchor : OmegaNode TreeN.zero) (b : TreeN)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ b) + -𝟙)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : U anchor = 𝟘)
    (c d : TreeN) (hne : c ≠ d)
    (hc : InL c (omegaSelectedChildIndices b)) (hd : InL d (omegaSelectedChildIndices b))
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaRealSelectedSideConstant root (omegaSelectedChildIndices b) U)
    (htail : OmegaRealTailTight U) :
    OmegaSelectedRealMeanSquareNull root (TreeN.succ b) U ↔
      OmegaSelectedRealDense root (omegaSelectedChildIndices b) U := by
  constructor
  · exact omegaSelectedRealNull_dense root b hp U hout hside htail
  · intro h
    exact omegaSelectedRealIntrinsic_meanSquareNull root b U
      ((omegaSelectedRealDense_iff_intrinsic root anchor (omegaSelectedChildIndices b)
        (omegaSelectedChildIndices_nodup b) U ha hz c d hne hc hd).mp h)

end Rootless
end LocalStar
