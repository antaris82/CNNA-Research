import Rootless_Global.G371SelectedSoftThreshold
import Rootless_Global.G322TrackedAddition
import Rootless_Global.G352UnaryTraceCompletion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaSelectedRationalDense (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) : Prop :=
  ∀ k : TreeN, ∃ V : OmegaNode TreeN.zero → QStar,
    OmegaFiniteSelectedVariation root cs V ∧
    omegaEnergyBound TreeN.zero (fun v => U v + -V v) (eps k)

def OmegaSelectedRationalIntrinsic (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) : Prop :=
  (∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘) ∧
  OmegaSelectedSideConstant root cs U ∧
  (∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
    (∀ v, InL v S → OmegaSelectedDescendant root cs v) ∧
    ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → abs (U v) ≤ eps k) ∧
  (∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero),
    NodupL A ∧ OmegaPrimitiveExteriorBound U A (eps k))

theorem omegaWalkEnergy_precision {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) : ∀ k : TreeN, ∃ j : TreeN,
    ∀ W : OmegaNode TreeN.zero → QStar,
      omegaEnergyBound TreeN.zero W (eps j) → abs (W u + -W v) ≤ eps k := by
  induction p with
  | refl v =>
    intro k
    refine ⟨k, fun W _ => ?_⟩
    rw [add_neg_cancel, abs_zero]
    exact eps_nonneg k
  | forward v c =>
    intro k
    refine ⟨k + k, fun W hW => ?_⟩
    have h := omegaEnergyBound_edge TreeN.zero W (eps (k+k)) hW (v,c)
    change (W v + -W (omegaStep TreeN.zero v c)) *
      (W v + -W (omegaStep TreeN.zero v c)) ≤ eps (k+k) at h
    rw [eps_add k k] at h
    exact Energy.abs_le_of_sq_le (eps_nonneg k) h
  | @reverse u v p ih =>
    intro k
    obtain ⟨j,hj⟩ := ih k
    refine ⟨j, fun W hW => ?_⟩
    rw [abs_sub_comm (W v) (W u)]
    exact hj W hW
  | @trans u v w p r ihp ihr =>
    intro k
    obtain ⟨a,ha⟩ := ihp (TreeN.succ k)
    obtain ⟨b,hb⟩ := ihr (TreeN.succ k)
    refine ⟨TreeN.maxN a b, fun W hW => ?_⟩
    have h1 := ha W (fun F hF => le_trans (hW F hF) (eps_le_eps (TreeN.le_maxN_left a b)))
    have h2 := hb W (fun F hF => le_trans (hW F hF) (eps_le_eps (TreeN.le_maxN_right a b)))
    have h := add_le_add h1 h2
    rw [eps_succ_add] at h
    rw [← CRing.sub_add_sub (W u) (W v) (W w)]
    exact le_trans (abs_add _ _) h

theorem omegaSelectedDense_walkApprox (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (h : OmegaSelectedRationalDense root cs U)
    (x y : OmegaNode TreeN.zero) (k j : TreeN) :
    ∃ V : OmegaNode TreeN.zero → QStar, OmegaFiniteSelectedVariation root cs V ∧
      omegaEnergyBound TreeN.zero (fun v => U v + -V v) (eps j) ∧
      abs ((U x + -V x) + -(U y + -V y)) ≤ eps k := by
  obtain ⟨i,hi⟩ := omegaWalkEnergy_precision (omegaCanonicalDataWalk x y) k
  obtain ⟨V,hV,hE⟩ := h (TreeN.maxN i j)
  refine ⟨V,hV,?_,hi (fun v => U v + -V v) ?_⟩
  · intro F hF
    exact le_trans (hE F hF) (eps_le_eps (TreeN.le_maxN_right i j))
  · intro F hF
    exact le_trans (hE F hF) (eps_le_eps (TreeN.le_maxN_left i j))

theorem omegaSelectedDense_exterior (root anchor : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (U : OmegaNode TreeN.zero → QStar)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : U anchor = 𝟘)
    (h : OmegaSelectedRationalDense root cs U) :
    ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘 := by
  intro x hx
  apply TreeR.eq_zero_of_abs_le_eps
  intro k
  obtain ⟨V,hV,_,hp⟩ := omegaSelectedDense_walkApprox root cs U h x anchor k k
  have ho := ((omegaFiniteCoMoving_intrinsic_iff root cs hcs V).mp hV).1
  simp only [ho x hx, ho anchor ha, hz, neg_zero, add_zero] at hp
  exact hp

theorem omegaSelectedDense_sideConstant (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (U : OmegaNode TreeN.zero → QStar)
    (h : OmegaSelectedRationalDense root cs U) : OmegaSelectedSideConstant root cs U := by
  intro v hv c hc x hx
  apply CRing.eq_of_add_neg_eq_zero
  apply TreeR.eq_zero_of_abs_le_eps
  intro k
  obtain ⟨V,hV,_,hp⟩ := omegaSelectedDense_walkApprox root cs U h x v k k
  rw [((omegaFiniteCoMoving_intrinsic_iff root cs hcs V).mp hV).2.1 v hv c hc x hx,
    CRing.sub_sub_sub_cancel] at hp
  exact hp

theorem omegaSelectedDense_pairBound (U V W : OmegaNode TreeN.zero → QStar)
    (k : TreeN)
    (hV : omegaEnergyBound TreeN.zero (fun x => U x + -V x) (eps (TreeN.succ (TreeN.succ k))))
    (hW : omegaEnergyBound TreeN.zero (fun x => U x + -W x) (eps (TreeN.succ (TreeN.succ k)))) :
    omegaEnergyBound TreeN.zero (fun x => V x + -W x) (eps k) := by
  intro F hF
  have hf : (fun x => V x + -W x) = (fun x => -(U x + -V x) + (U x + -W x)) := by
    funext x
    rw [neg_add, neg_neg, add_comm (-U x) (V x), CRing.sub_add_sub]
  rw [hf]
  have ht := omegaGeneral_energyOn_triangle (fun x => -(U x + -V x)) (fun x => U x + -W x) F
  rw [omegaUnary_energyOn_neg] at ht
  exact le_trans ht (by
    have hh := add_le_add (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg (hV F hF))
      (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg (hW F hF))
    rw [omegaGeneralFourEps_shift k] at hh
    exact hh)

theorem omegaSelectedDense_vanish (root anchor : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (U : OmegaNode TreeN.zero → QStar)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : U anchor = 𝟘)
    (h : OmegaSelectedRationalDense root cs U)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs) :
    ∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
      (∀ v, InL v S → OmegaSelectedDescendant root cs v) ∧
      ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → abs (U v) ≤ eps k := by
  intro k
  let l := TreeN.succ k
  let j := TreeN.succ (TreeN.succ (l+l))
  obtain ⟨V,hV,hVE⟩ := h j
  obtain ⟨_,_,S,hS,hzero⟩ := (omegaFiniteCoMoving_intrinsic_iff root cs hcs V).mp hV
  refine ⟨S,hS,?_⟩
  intro v hv hn
  obtain ⟨W,hW,hWE,hp⟩ := omegaSelectedDense_walkApprox root cs U h v anchor l j
  have hWa := ((omegaFiniteCoMoving_intrinsic_iff root cs hcs W).mp hW).1 anchor ha
  simp only [hz,hWa,neg_zero,add_zero] at hp
  have hE := omegaSelectedDense_pairBound U W V (l+l) hWE hVE
  have hq := omegaFiniteSelectedVariation_difference_square root v cs hcs W V hW hV hv c d hne hc hd (eps (l+l)) hE
  rw [hzero v hv hn,neg_zero,add_zero,eps_add l l] at hq
  have hw := Energy.abs_le_of_sq_le (eps_nonneg l) hq
  have hh := le_trans (abs_le_abs_add_abs_sub (U v) (W v)) (add_le_add hw hp)
  rw [eps_succ_add] at hh
  exact hh

theorem omegaSelectedDense_tail (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (h : OmegaSelectedRationalDense root cs U) :
    ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero),
      NodupL A ∧ OmegaPrimitiveExteriorBound U A (eps k) := by
  intro k
  obtain ⟨V,hV,hE⟩ := h k
  obtain ⟨moves,_,he⟩ := hV
  obtain ⟨S,hS⟩ := omegaFiniteCoMoving_finiteGradient moves
  let A := FTree.dedupL S
  refine ⟨A,FTree.nodup_dedupL S,?_⟩
  intro F hF
  change sumL F (omegaPrimitiveExteriorCost U A) ≤ eps k
  refine le_trans (sumL_le (l := F) (g := omegaEdgeCost TreeN.zero (fun v => U v + -V v)) ?_) (hE F hF)
  intro e _
  unfold omegaPrimitiveExteriorCost
  cases hm : memB e A with
  | true =>
    change (𝟘 : QStar) ≤ omegaEdgeCost TreeN.zero (fun v => U v + -V v) e
    exact mul_self_nonneg _
  | false =>
    have hn : ¬ InL e S := fun hs => by
      have ht := (memB_iff e A).mpr ((FTree.mem_dedupL S e).mpr hs)
      rw [hm] at ht
      cases ht
    have hd : omegaEdgeDrop TreeN.zero V e = 𝟘 := by rw [he]; exact hS e hn
    change omegaEdgeCost TreeN.zero U e ≤ omegaEdgeCost TreeN.zero (fun v => U v + -V v) e
    unfold omegaEdgeCost
    rw [omegaEdgeDrop_sub_potentials,hd,neg_zero,add_zero]
    exact le_refl _

theorem omegaSelectedRationalDense_iff_intrinsic (root anchor : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : OmegaNode TreeN.zero → QStar)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : U anchor = 𝟘)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs) :
    OmegaSelectedRationalDense root cs U ↔ OmegaSelectedRationalIntrinsic root cs U := by
  constructor
  · intro h
    exact ⟨omegaSelectedDense_exterior root anchor cs hcs U ha hz h,
      omegaSelectedDense_sideConstant root cs hcs U h,
      omegaSelectedDense_vanish root anchor cs hcs U ha hz h c d hne hc hd,
      omegaSelectedDense_tail root cs U h⟩
  · intro ⟨hout,hside,hvanish,htail⟩
    exact omegaFiniteSelectedVariation_rational_dense root cs hcs U hout hside hvanish htail


theorem omegaSelectedRationalDense_bounded (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (h : OmegaSelectedRationalDense root cs U) :
    omegaBoundedEnergy TreeN.zero U := by
  obtain ⟨V,hV,hE⟩ := h TreeN.zero
  obtain ⟨B,hB⟩ := omegaFiniteSelectedVariation_bounded root cs V hV
  refine ⟨omegaGeneralTwo * eps (K := QStar) TreeN.zero + omegaGeneralTwo * B,?_⟩
  intro F hF
  have hf : U = fun v => (U v + -V v) + V v := by
    funext v
    rw [LocalStar.sub_add_cancel']
  have ht := omegaGeneral_energyOn_triangle (fun v => U v + -V v) V F
  rw [← hf] at ht
  exact le_trans ht (add_le_add (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg (hE F hF))
    (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg (hB F hF)))

end Rootless
end LocalStar
