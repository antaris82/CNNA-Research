import Rootless_Global.G391SelectedMeanSquareNull
import Rootless_Global.G379RealFiniteProbePolarization
import Foundation.WordAlgebra

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSelectedWordNode_appL (axis : TreeN) (root : OmegaNode axis) {q : TreeN}
    (w u : Word (Child q)) :
    omegaSelectedWordNode axis root (appL w u) =
      omegaSelectedWordNode axis (omegaSelectedWordNode axis root u) w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change omegaStep axis (omegaSelectedWordNode axis root (appL w u)) c.idx =
      omegaStep axis (omegaSelectedWordNode axis (omegaSelectedWordNode axis root u) w) c.idx
    rw [ih]

theorem omegaCylinderLevelCount_add (q k d : TreeN) :
    omegaWordLevelCount q (k+d) = omegaWordLevelCount q k * omegaWordLevelCount q d := by
  induction k with
  | nil =>
    change omegaWordLevelCount q d = 𝟙 * omegaWordLevelCount q d
    rw [one_mul]
  | cons c k ih =>
    cases c
    change natCast q * omegaWordLevelCount q (k+d) =
      (natCast q * omegaWordLevelCount q k) * omegaWordLevelCount q d
    rw [ih, mul_assoc]

theorem omegaCylinderWeight_suffix (q k d : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    omegaSectorCylinderWeight q k = omegaWordLevelCount q d * omegaSectorCylinderWeight q (k+d) := by
  unfold omegaSectorCylinderWeight
  rw [omegaCylinderLevelCount_add, inv_mul_distrib
    (ne_zero_of_pos (omegaCylinderLevelCount_pos q k hq))
    (ne_zero_of_pos (omegaCylinderLevelCount_pos q d hq))]
  rw [mul_left_comm, mul_inv_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q d hq)), mul_one]

theorem omegaCylinderSuffix_sum_le (q k : TreeN) (u : Word (Child q))
    (f : Word (Child q) → QStar) (hf : ∀ w, 𝟘 ≤ f w) :
    omegaWordLevelSum q k (fun w => f (appL w u)) ≤
      omegaWordLevelSum q (k + Word.depth u) f := by
  let A := mapL (fun w => appL w u) (omegaSectorWords q k)
  let B := omegaSectorWords q (k + Word.depth u)
  have hA : NodupL A := sectorNodupMap _ _ (fun a b h => WordAlg.appL_right_cancel h) (omegaSectorWords_nodup q k)
  have hAB : ∀ w, InL w A → InL w B := by
    intro w hw
    obtain ⟨v,hv,he⟩ := inL_mapL_inv hw
    have hd : Word.depth w = k + Word.depth u := by
      rw [he, WordAlg.depth_appL, omegaSectorWords_depth q k v hv]
    have hm := omegaSectorWords_complete q w
    rw [hd] at hm
    exact hm
  have h := sectorSum_le_cover A B f hA (omegaSectorWords_nodup _ _) hf
    (fun w hw hn => (hn (hAB w hw)).elim)
  change sumL (mapL (fun w => appL w u) (omegaSectorWords q k)) f ≤ sumL B f at h
  rw [sectorSumMap, omegaSectorWords_sum] at h
  change _ ≤ sumL (omegaSectorWords q (k+Word.depth u)) f at h
  rw [omegaSectorWords_sum] at h
  exact h

theorem omegaCylinderSectorMean_suffix_le (q k : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (f : Word (Child q) → QStar) (hf : ∀ w, 𝟘 ≤ f w) :
    omegaSectorCylinderMean q k (fun w => f (appL w u)) ≤
      omegaWordLevelCount q (Word.depth u) * omegaSectorCylinderMean q (k+Word.depth u) f := by
  unfold omegaSectorCylinderMean
  have h := mul_le_mul_of_nonneg_left (omegaSectorCylinderWeight_nonneg q hq k)
    (omegaCylinderSuffix_sum_le q k u f hf)
  refine le_trans h ?_
  rw [omegaCylinderWeight_suffix q k (Word.depth u) hq, mul_assoc]
  exact le_refl _

theorem omegaSelectedRationalMeanSquareNull_local (root : OmegaNode TreeN.zero) (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (U : OmegaNode TreeN.zero → QStar)
    (h : OmegaSelectedRationalMeanSquareNull root q U) (u : Word (Child q)) :
    OmegaSelectedRationalMeanSquareNull (omegaSelectedWordNode TreeN.zero root u) q U := by
  intro k
  let C := omegaWordLevelCount q (Word.depth u)
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps C (le_of_lt (omegaCylinderLevelCount_pos q _ hq)) k
  obtain ⟨N,hN⟩ := h j
  refine ⟨N,?_⟩
  intro n hn
  let f : Word (Child q) → QStar := fun w => U (omegaSelectedWordNode TreeN.zero root w) * U (omegaSelectedWordNode TreeN.zero root w)
  have hs := omegaCylinderSectorMean_suffix_le q n hq u f (fun w => mul_self_nonneg _)
  have he : (fun w => f (appL w u)) = (fun w => U (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero root u) w) * U (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero root u) w)) := by
    funext w
    dsimp only [f]
    rw [omegaSelectedWordNode_appL]
  rw [he] at hs
  have hb := hN (n+Word.depth u) (TreeN.le_trans hn (TreeN.le_add n (Word.depth u)))
  exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left (le_of_lt (omegaCylinderLevelCount_pos q _ hq)) hb) hj)

theorem omegaRationalNull_root_square_budget (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) < natCast q + -𝟙) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (hnull : OmegaSelectedRationalMeanSquareNull root q U)
    (M : QStar) (hM : 𝟘 ≤ M)
    (hlocal : ∀ k, omegaEnergyOn TreeN.zero U (omegaSectorWindowEdges q TreeN.zero root TreeN.zero k) ≤ M) :
    U root * U root ≤ omegaGeneralTwo * (inv (natCast q + -𝟙) * M) := by
  apply TOField.le_of_forall_le_add_eps
  intro k
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps omegaGeneralTwo omegaGeneralTwo_nonneg k
  obtain ⟨n,hn⟩ := hnull j
  let f : Word (Child q) → QStar := fun w => U (omegaSelectedWordNode TreeN.zero root w)
  let a := omegaSectorCylinderMean q n f
  have hm : a*a ≤ eps (K := QStar) j := le_trans (omegaSectorCylinderMean_square_le q n hq f) (hn n (TreeN.le_refl n))
  have hb := omegaSectorCylinder_rootMean_local_budget q hq TreeN.zero root U n M (hlocal n)
  have hw := omegaSectorWindowWeight_bound q hq hp TreeN.zero n
  have hw0 : omegaSectorCylinderWeight q TreeN.zero = 𝟙 := inv_one
  rw [hw0, one_mul] at hw
  have hd : (U root + -a)*(U root + -a) ≤ inv (natCast q + -𝟙) * M :=
    le_trans hb (mul_le_mul_of_nonneg_right hM hw)
  have ht := omegaGeneral_square_triangle (U root + -a) a
  rw [LocalStar.sub_add_cancel'] at ht
  exact le_trans ht (add_le_add (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg hd)
    (le_trans (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg hm) hj))

theorem omegaRegularSectorNode_selected_image (root : OmegaNode TreeN.zero) (b : TreeN)
    (v : OmegaNode TreeN.zero) (hv : OmegaSelectedDescendant root (omegaSelectedChildIndices b) v) :
    ∃ w : Word (Child (TreeN.succ b)), omegaSelectedWordNode TreeN.zero root w = v := by
  induction hv with
  | origin => exact ⟨[],rfl⟩
  | child hv c hc ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨d,_,hd⟩ := inL_mapL_inv hc
    refine ⟨d :: w,?_⟩
    rw [omegaSelectedWordNode_cons,hw,← hd]

theorem omegaSectorWindow_after_cover (q : TreeN) (root : OmegaNode TreeN.zero)
    (A : List (OmegaOrientedEdge TreeN.zero)) (u : Word (Child q))
    (hu : TreeN.PathLE (omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) (mapL Prod.fst A)) (Word.depth u))
    (k : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaSectorWindowEdges q TreeN.zero (omegaSelectedWordNode TreeN.zero root u) TreeN.zero k)) :
    ¬ InL e A := by
  intro ha
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero
    (omegaSelectedWordNode TreeN.zero root u) q _ e
    (omegaSectorWindowEdges_in_cut q TreeN.zero _ TreeN.zero k e he)
  have hn : TreeN.PathLE (omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) (mapL Prod.fst A))
      (Word.depth (appL w u)) := by
    rw [WordAlg.depth_appL, CSR.add_comm]
    exact TreeN.le_trans hu (TreeN.le_add (Word.depth u) (Word.depth w))
  have havoid := omegaRegularSectorNode_avoids_after root e.1 q (mapL Prod.fst A)
    (inL_mapL Prod.fst ha) (appL w u) hn
  apply havoid
  rw [omegaSelectedWordNode_appL]
  exact congrArg Prod.fst hw.symm

theorem omegaSectorWindow_after_tail_budget (q : TreeN) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (A : List (OmegaOrientedEdge TreeN.zero)) (M : QStar)
    (hA : OmegaPrimitiveExteriorBound U A M) (u : Word (Child q))
    (hu : TreeN.PathLE (omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) (mapL Prod.fst A)) (Word.depth u))
    (k : TreeN) :
    omegaEnergyOn TreeN.zero U (omegaSectorWindowEdges q TreeN.zero (omegaSelectedWordNode TreeN.zero root u) TreeN.zero k) ≤ M := by
  let F := omegaSectorWindowEdges q TreeN.zero (omegaSelectedWordNode TreeN.zero root u) TreeN.zero k
  have he : omegaEnergyOn TreeN.zero U F = sumL F (omegaPrimitiveExteriorCost U A) := by
    unfold omegaEnergyOn
    apply sumL_congr
    intro e he
    unfold omegaPrimitiveExteriorCost
    rw [ite_eq_right (by intro hm; exact omegaSectorWindow_after_cover q root A u hu k e he ((memB_iff e A).mp hm))]
  rw [he]
  exact hA F (omegaSectorWindowEdges_nodup q TreeN.zero _ TreeN.zero k)

theorem omegaSelectedRationalNull_uniform (root : OmegaNode TreeN.zero) (b : TreeN)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ b) + -𝟙)
    (U : OmegaNode TreeN.zero → QStar)
    (hnull : OmegaSelectedRationalMeanSquareNull root (TreeN.succ b) U)
    (htail : ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero), NodupL A ∧ OmegaPrimitiveExteriorBound U A (eps k)) :
    ∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
      (∀ v, InL v S → OmegaSelectedDescendant root (omegaSelectedChildIndices b) v) ∧
      ∀ v, OmegaSelectedDescendant root (omegaSelectedChildIndices b) v → ¬ InL v S → abs (U v) ≤ eps k := by
  intro k
  let q := TreeN.succ b
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ b)
  let p : QStar := natCast q + -𝟙
  let C := omegaGeneralTwo * inv p
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps C (mul_nonneg omegaGeneralTwo_nonneg (le_of_lt (inv_pos hp))) (k+k)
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
    have hn := omegaSelectedRationalMeanSquareNull_local root q hq U hnull w
    have hb := omegaRationalNull_root_square_budget q hq hp (omegaSelectedWordNode TreeN.zero root w)
      U hn (eps j) (eps_nonneg j) (omegaSectorWindow_after_tail_budget q root U A (eps j) hA w hd)
    rw [hw, ← mul_assoc] at hb
    have hs := le_trans hb hj
    rw [eps_add k k] at hs
    exact Energy.abs_le_of_sq_le (eps_nonneg (K := QStar) k) hs

theorem omegaSelectedRationalNull_dense (root : OmegaNode TreeN.zero) (b : TreeN)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ b) + -𝟙)
    (U : OmegaNode TreeN.zero → QStar)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaSelectedSideConstant root (omegaSelectedChildIndices b) U)
    (htail : ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero), NodupL A ∧ OmegaPrimitiveExteriorBound U A (eps k))
    (hnull : OmegaSelectedRationalMeanSquareNull root (TreeN.succ b) U) :
    OmegaSelectedRationalDense root (omegaSelectedChildIndices b) U := by
  exact omegaFiniteSelectedVariation_rational_dense root (omegaSelectedChildIndices b) (omegaSelectedChildIndices_nodup b) U
    hout hside (omegaSelectedRationalNull_uniform root b hp U hnull htail) htail

theorem omegaSelectedRationalNull_iff_dense (root anchor : OmegaNode TreeN.zero) (b : TreeN)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ b) + -𝟙)
    (U : OmegaNode TreeN.zero → QStar)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : U anchor = 𝟘)
    (c d : TreeN) (hne : c ≠ d)
    (hc : InL c (omegaSelectedChildIndices b)) (hd : InL d (omegaSelectedChildIndices b))
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaSelectedSideConstant root (omegaSelectedChildIndices b) U)
    (htail : ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero), NodupL A ∧ OmegaPrimitiveExteriorBound U A (eps k)) :
    OmegaSelectedRationalMeanSquareNull root (TreeN.succ b) U ↔
      OmegaSelectedRationalDense root (omegaSelectedChildIndices b) U := by
  constructor
  · exact omegaSelectedRationalNull_dense root b hp U hout hside htail
  · intro h
    exact omegaSelectedRationalIntrinsic_meanSquareNull root b U
      ((omegaSelectedRationalDense_iff_intrinsic root anchor (omegaSelectedChildIndices b)
        (omegaSelectedChildIndices_nodup b) U ha hz c d hne hc hd).mp h)

end Rootless
end LocalStar
