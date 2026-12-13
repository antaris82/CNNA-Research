import Rootless_Global.G373RealSelectedSoftThreshold
import Rootless_Global.G374SelectedIntrinsicClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaSelectedSupportEdges (cs : List TreeN) (S : List (OmegaNode TreeN.zero)) :
    List (OmegaOrientedEdge TreeN.zero) :=
  FTree.dedupL (bindL (fun v => omegaCoMovingCenterEdges v cs) S)

theorem omegaRealSelectedFiniteSupport_fixedCoverApprox (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaRealSelectedSideConstant root cs U)
    (S : List (OmegaNode TreeN.zero)) (hS : ∀ v, InL v S → OmegaSelectedDescendant root cs v)
    (hz : ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → U v = 𝟘) (k : TreeN) :
    ∃ V : OmegaNode TreeN.zero → QStar, OmegaFiniteSelectedVariation root cs V ∧
      (∀ v, TreeR.RClose (U v) (TreeR.ofQ (V v)) (eps k)) ∧
      ∀ e, ¬ InL e (omegaSelectedSupportEdges cs S) → omegaEdgeDrop TreeN.zero V e = 𝟘 := by
  let T := FTree.dedupL S
  have hT : ∀ v, InL v T → OmegaSelectedDescendant root cs v :=
    fun v hv => hS v ((FTree.mem_dedupL S v).mp hv)
  obtain ⟨f, hf⟩ := omegaFiniteRealValues_rationalApprox T U k
  let moves := omegaSelectedPointMoves cs hcs T f
  let V := omegaFiniteCoMovingPotential moves
  have hm := omegaSelectedPointMoves_valid root cs hcs T f hT
  have hselected : ∀ v, OmegaSelectedDescendant root cs v →
      TreeR.RClose (U v) (TreeR.ofQ (V v)) (eps k) := by
    intro v hv
    cases he : memB v T with
    | true =>
      have ht := (memB_iff v T).mp he
      change TreeR.RClose (U v) (TreeR.ofQ (omegaFiniteCoMovingPotential moves v)) (eps k)
      rw [omegaSelectedPointMoves_at root cs hcs T (FTree.nodup_dedupL S) f hT v hv ht]
      exact hf v ht
    | false =>
      have hn : ¬ InL v T := by
        intro hh
        rw [(memB_iff v T).mpr hh] at he
        cases he
      change TreeR.RClose (U v) (TreeR.ofQ (omegaFiniteCoMovingPotential moves v)) (eps k)
      rw [omegaSelectedPointMoves_off root cs hcs T f hT v hv hn,
        hz v hv (fun hs => hn ((FTree.mem_dedupL S v).mpr hs)), TreeR.ofQ_zero]
      exact TreeR.rclose_self _ _ (eps_nonneg k)
  have hzero : ∀ e, ¬ InL e (omegaSelectedSupportEdges cs S) →
      omegaEdgeDrop TreeN.zero V e = 𝟘 := by
    apply omegaFiniteCoMoving_drop_zero_outside_cover moves (omegaSelectedSupportEdges cs S)
    intro m hm e he
    obtain ⟨v, hv, heq⟩ := inL_mapL_inv hm
    rw [heq] at he
    exact (FTree.mem_dedupL _ e).mpr ((inL_bindL_iff _ S e).mpr
      ⟨v, (FTree.mem_dedupL S v).mp hv, he⟩)
  refine ⟨V, ⟨moves, hm, rfl⟩, ?_, hzero⟩
  intro x
  letI : Decidable (OmegaInCone TreeN.zero root x) := omegaConeDecidable root x
  by_cases hx : OmegaInCone TreeN.zero root x
  · cases omegaSelectedDescendant_or_sideCone root cs x hx with
    | inl hs => exact hselected x hs
    | inr hs =>
      obtain ⟨v, hv, c, hc, hcone⟩ := hs
      change TreeR.RClose (U x) (TreeR.ofQ (omegaFiniteCoMovingPotential moves x)) (eps k)
      rw [hside v hv c hc x hcone, omegaFiniteCoMoving_sideConstant root cs moves hm v hv c hc x hcone]
      exact hselected v hv
  · change TreeR.RClose (U x) (TreeR.ofQ (omegaFiniteCoMovingPotential moves x)) (eps k)
    rw [hout x hx, omegaSelectedPointMoves_outside_root root cs hcs T f hT x hx, TreeR.ofQ_zero]
    exact TreeR.rclose_self _ _ (eps_nonneg k)


theorem omegaRealSelectedSupport_drop_zero (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaRealSelectedSideConstant root cs U)
    (S : List (OmegaNode TreeN.zero)) (hS : ∀ v, InL v S → OmegaSelectedDescendant root cs v)
    (hz : ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → U v = 𝟘)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e (omegaSelectedSupportEdges cs S)) :
    omegaRealEdgeDrop U e = 𝟘 := by
  unfold omegaRealEdgeDrop
  have heq : U e.1 = U (omegaStep TreeN.zero e.1 e.2) := by
    apply TreeR.le_antisymm
    · apply TreeR.le_of_forall_le_add_eps
      intro k
      obtain ⟨V,_,hclose,hdrop⟩ := omegaRealSelectedFiniteSupport_fixedCoverApprox root cs hcs U hout hside S hS hz (TreeN.succ k)
      have h := hdrop e he
      change V e.1 + -V (omegaStep TreeN.zero e.1 e.2) = 𝟘 at h
      have hv := CRing.eq_of_add_neg_eq_zero h
      have hl := (hclose e.1).1
      rw [hv] at hl
      have hh := TreeR.le_add_add hl (hclose (omegaStep TreeN.zero e.1 e.2)).2
      rw [eps_succ_add] at hh
      exact hh
    · apply TreeR.le_of_forall_le_add_eps
      intro k
      obtain ⟨V,_,hclose,hdrop⟩ := omegaRealSelectedFiniteSupport_fixedCoverApprox root cs hcs U hout hside S hS hz (TreeN.succ k)
      have h := hdrop e he
      change V e.1 + -V (omegaStep TreeN.zero e.1 e.2) = 𝟘 at h
      have hv := CRing.eq_of_add_neg_eq_zero h
      have hl := (hclose (omegaStep TreeN.zero e.1 e.2)).1
      rw [← hv] at hl
      have hh := TreeR.le_add_add hl (hclose e.1).2
      rw [eps_succ_add] at hh
      exact hh
  rw [heq,add_neg_cancel]

theorem omegaRealClose_residual_clip (x y : TreeR QStar) (δ : QStar) (hδ : 𝟘 ≤ δ)
    (h : TreeR.RClose x y δ) : omegaRealClip δ hδ (x + -y) = x + -y := by
  apply omegaRealClip_eq
  · have ht := TreeR.add_le_add_right (-y) h.2
    rw [add_neg_cancel, add_right_comm x (TreeR.ofQ δ) (-y)] at ht
    have ht' := TreeR.add_le_add_right (-TreeR.ofQ δ) ht
    rw [zero_add, add_assoc, add_neg_cancel, add_zero, ← TreeR.ofQ_neg] at ht'
    exact ht'
  · have ht := TreeR.add_le_add_right (-y) h.1
    rw [add_right_comm y (TreeR.ofQ δ) (-y), add_neg_cancel, zero_add] at ht
    exact ht

theorem omegaRealUniformApprox_edge (U : OmegaNode TreeN.zero → TreeR QStar)
    (V : OmegaNode TreeN.zero → QStar) (δ : QStar) (hδ : 𝟘 ≤ δ)
    (h : ∀ v, TreeR.RClose (U v) (TreeR.ofQ (V v)) δ) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (fun v => U v + -TreeR.ofQ (V v)) e ≤ TreeR.ofQ ((δ + δ) * (δ + δ)) := by
  let x := e.1
  let y := omegaStep TreeN.zero e.1 e.2
  have hh := omegaRealClip_square_small δ hδ (U x + -TreeR.ofQ (V x)) (U y + -TreeR.ofQ (V y))
  rw [omegaRealClose_residual_clip _ _ δ hδ (h x), omegaRealClose_residual_clip _ _ δ hδ (h y)] at hh
  exact hh

theorem omegaRealSelectedFiniteSupport_rational_energy (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealSelectedFiniteSupport root cs U) (k : TreeN) :
    ∃ V : OmegaNode TreeN.zero → QStar, OmegaFiniteSelectedVariation root cs V ∧
      ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + -TreeR.ofQ (V v)) F ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨hout,hside,S,hS,hz⟩ := hU
  let A := omegaSelectedSupportEdges cs S
  have hA : NodupL A := FTree.nodup_dedupL _
  obtain ⟨j,hj⟩ := omegaSoftThreshold_precision A k
  obtain ⟨V,hV,hclose,hdrop⟩ := omegaRealSelectedFiniteSupport_fixedCoverApprox root cs hcs U hout hside S hS hz j
  refine ⟨V,hV,?_⟩
  intro F hF
  let t := (eps (K := QStar) j + eps j) * (eps j + eps j)
  have hh : omegaRealEnergyOn (fun v => U v + -TreeR.ofQ (V v)) F ≤
      SComplex.sumRL F (fun e => TreeR.ofQ (ind (memB e A) * t)) := by
    apply SComplex.sumRL_le
    intro e _
    cases he : memB e A with
    | true =>
      rw [ind_true,one_mul]
      exact omegaRealUniformApprox_edge U V (eps j) (eps_nonneg j) hclose e
    | false =>
      rw [ind_false,zero_mul,TreeR.ofQ_zero]
      have hn : ¬ InL e A := (memB_false_iff e A).mp he
      have hUe := omegaRealSelectedSupport_drop_zero root cs hcs U hout hside S hS hz e hn
      have hVe := hdrop e hn
      unfold omegaRealEdgeCost
      rw [omegaRealEdgeDrop_sub,omegaRealEdgeDrop_ofQ,hUe,hVe,TreeR.ofQ_zero,neg_zero,add_zero,zero_mul]
      exact TreeR.le_refl _
  rw [SComplex.sumRL_ofQ] at hh
  exact TreeR.le_trans hh (TreeR.ofQ_le_ofQ (TOField.le_trans (omegaSoftThreshold_probe_count A F hA hF t (mul_self_nonneg _))
    (TOField.le_trans hj (eps_le_eps (TreeN.le_succ k)))))

theorem omegaRealSelected_rational_dense (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaRealSelectedSideConstant root cs U)
    (hvanish : ∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
      (∀ v, InL v S → OmegaSelectedDescendant root cs v) ∧
      ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → TreeR.RClose (U v) 𝟘 (eps k))
    (htail : ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero),
      NodupL A ∧ OmegaRealPrimitiveExteriorBound U A (eps k)) (k : TreeN) :
    ∃ V : OmegaNode TreeN.zero → QStar, OmegaFiniteSelectedVariation root cs V ∧
      ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + -TreeR.ofQ (V v)) F ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let l := TreeN.succ (TreeN.succ k)
  obtain ⟨A,hA,hrest⟩ := htail (TreeN.succ l)
  obtain ⟨j,hj⟩ := omegaSoftThreshold_precision A l
  obtain ⟨S,hS,hsmall⟩ := hvanish j
  let W := fun v => omegaRealSoftThreshold (eps j) (eps_nonneg j) (U v)
  have hW := omegaRealSoftThreshold_finiteSupport root cs U (eps j) (eps_nonneg j) hout hside S hS hsmall
  obtain ⟨V,hV,hVE⟩ := omegaRealSelectedFiniteSupport_rational_energy root cs hcs W hW l
  refine ⟨V,hV,?_⟩
  intro F hF
  have hUW := omegaRealSoftThreshold_error_bound U (eps j) (eps_nonneg j) A hA (eps (TreeN.succ l)) hrest F hF
  have hb := TOField.add_le_add_right (eps (K := QStar) (TreeN.succ l)) hj
  rw [eps_succ_add] at hb
  have h1 : omegaRealEnergyOn (fun v => U v + -W v) F ≤ TreeR.ofQ (eps (K := QStar) l) :=
    TreeR.le_trans hUW (TreeR.ofQ_le_ofQ hb)
  have hf : (fun v => U v + -TreeR.ofQ (V v)) = (fun v => (U v + -W v) + (W v + -TreeR.ofQ (V v))) := by
    funext v
    rw [CRing.sub_add_sub]
  rw [hf]
  have ht := omegaRealEnergyOn_triangle (fun v => U v + -W v) (fun v => W v + -TreeR.ofQ (V v)) F
  have hs := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h1)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hVE F hF))
  rw [omegaRealFourEps_shift k] at hs
  exact TreeR.le_trans ht hs

end Rootless
end LocalStar
