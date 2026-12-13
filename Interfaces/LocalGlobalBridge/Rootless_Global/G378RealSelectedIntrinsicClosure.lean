import Rootless_Global.G375RealSelectedEnergyDensity
import Rootless_Global.G0j48StrongToEdgewiseConvergence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaSelectedRealDense (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ V : OmegaNode TreeN.zero → QStar, OmegaFiniteSelectedVariation root cs V ∧
    ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + -TreeR.ofQ (V v)) F ≤ TreeR.ofQ (eps (K := QStar) k)

def OmegaSelectedRealIntrinsic (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  (∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘) ∧
  OmegaRealSelectedSideConstant root cs U ∧
  (∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
    (∀ v, InL v S → OmegaSelectedDescendant root cs v) ∧
    ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → TreeR.RClose (U v) 𝟘 (eps k)) ∧
  (∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero),
    NodupL A ∧ OmegaRealPrimitiveExteriorBound U A (eps k))

theorem omegaRealClose_translate (x y z : TreeR QStar) (δ : QStar) (h : TreeR.RClose x y δ) :
    TreeR.RClose (x+z) (y+z) δ := by
  constructor
  · have hh := TreeR.add_le_add_right z h.1
    rw [add_right_comm y (TreeR.ofQ δ) z] at hh
    exact hh
  · have hh := TreeR.add_le_add_right z h.2
    rw [add_right_comm x (TreeR.ofQ δ) z] at hh
    exact hh

theorem omegaRealClose_all_eps_eq (x y : TreeR QStar) (h : ∀ k : TreeN, TreeR.RClose x y (eps k)) : x = y :=
  TreeR.le_antisymm (TreeR.le_of_forall_le_add_eps (fun k => (h k).1))
    (TreeR.le_of_forall_le_add_eps (fun k => (h k).2))

theorem omegaRealWalkEnergy_precision {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) : ∀ k : TreeN, ∃ j : TreeN,
    ∀ W : OmegaNode TreeN.zero → TreeR QStar,
      (∀ F, NodupL F → omegaRealEnergyOn W F ≤ TreeR.ofQ (eps (K := QStar) j)) →
      TreeR.RClose (W u) (W v) (eps k) := by
  induction p with
  | refl v =>
    intro k
    exact ⟨k,fun W _ => TreeR.rclose_self (W v) _ (eps_nonneg k)⟩
  | forward v c =>
    intro k
    refine ⟨k+k,fun W hW => ?_⟩
    let x := W v
    let y := W (omegaStep TreeN.zero v c)
    let r := TreeR.ofQ (eps (K := QStar) k)
    have h := hW [(v,c)] ⟨fun he => he.elim,trivial⟩
    rw [omegaRealEnergyOn_singleton] at h
    change (x + -y) * (x + -y) ≤ TreeR.ofQ (eps (K := QStar) (k+k)) at h
    rw [eps_add k k,TreeR.ofQ_mul] at h
    have hr : (𝟘 : TreeR QStar) < r := TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) k)
    obtain ⟨hu,hl⟩ := omegaReal_square_le_two_sided (x + -y) r hr h
    constructor
    · have ht := TreeR.add_le_add_right y hu
      rw [add_assoc,neg_add_cancel,add_zero,add_comm r y] at ht
      exact ht
    · rw [CRing.neg_sub' y x] at hl
      have ht := TreeR.add_le_add_right x hl
      rw [add_assoc,neg_add_cancel,add_zero,add_comm r x] at ht
      exact ht
  | reverse p ih =>
    intro k
    obtain ⟨j,hj⟩ := ih k
    exact ⟨j,fun W hw => TreeR.rclose_symm (hj W hw)⟩
  | trans p r ihp ihr =>
    intro k
    obtain ⟨a,ha⟩ := ihp (TreeN.succ k)
    obtain ⟨b,hb⟩ := ihr (TreeN.succ k)
    refine ⟨TreeN.maxN a b,fun W hW => ?_⟩
    have h1 := ha W (fun F hF => TreeR.le_trans (hW F hF) (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_left a b))))
    have h2 := hb W (fun F hF => TreeR.le_trans (hW F hF) (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_right a b))))
    have ht := TreeR.rclose_trans h1 h2
    rw [eps_succ_add] at ht
    exact ht

theorem omegaSelectedRealDense_walkApprox (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (h : OmegaSelectedRealDense root cs U)
    (x y : OmegaNode TreeN.zero) (k j : TreeN) :
    ∃ V : OmegaNode TreeN.zero → QStar, OmegaFiniteSelectedVariation root cs V ∧
      (∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + -TreeR.ofQ (V v)) F ≤ TreeR.ofQ (eps (K := QStar) j)) ∧
      TreeR.RClose (U x + -TreeR.ofQ (V x)) (U y + -TreeR.ofQ (V y)) (eps k) := by
  obtain ⟨i,hi⟩ := omegaRealWalkEnergy_precision (omegaCanonicalDataWalk x y) k
  obtain ⟨V,hV,hE⟩ := h (TreeN.maxN i j)
  refine ⟨V,hV,?_,hi (fun v => U v + -TreeR.ofQ (V v)) ?_⟩
  · intro F hF
    exact TreeR.le_trans (hE F hF) (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_right i j)))
  · intro F hF
    exact TreeR.le_trans (hE F hF) (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_left i j)))

theorem omegaSelectedRealDense_exterior (root anchor : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (U : OmegaNode TreeN.zero → TreeR QStar)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : U anchor = 𝟘)
    (h : OmegaSelectedRealDense root cs U) :
    ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘 := by
  intro x hx
  apply omegaRealClose_all_eps_eq
  intro k
  obtain ⟨V,hV,_,hp⟩ := omegaSelectedRealDense_walkApprox root cs U h x anchor k k
  have ho := ((omegaFiniteCoMoving_intrinsic_iff root cs hcs V).mp hV).1
  simp only [ho x hx,ho anchor ha,hz,TreeR.ofQ_zero,neg_zero,add_zero] at hp
  exact hp

theorem omegaSelectedRealDense_sideConstant (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : OmegaSelectedRealDense root cs U) : OmegaRealSelectedSideConstant root cs U := by
  intro v hv c hc x hx
  apply omegaRealClose_all_eps_eq
  intro k
  obtain ⟨V,hV,_,hp⟩ := omegaSelectedRealDense_walkApprox root cs U h x v k k
  rw [((omegaFiniteCoMoving_intrinsic_iff root cs hcs V).mp hV).2.1 v hv c hc x hx] at hp
  have hh := omegaRealClose_translate _ _ (TreeR.ofQ (V v)) (eps k) hp
  rw [LocalStar.sub_add_cancel' (U x) (TreeR.ofQ (V v)),
    LocalStar.sub_add_cancel' (U v) (TreeR.ofQ (V v))] at hh
  exact hh

theorem omegaSelectedRealDense_pairBound (U : OmegaNode TreeN.zero → TreeR QStar)
    (V W : OmegaNode TreeN.zero → QStar) (k : TreeN)
    (hV : ∀ F, NodupL F → omegaRealEnergyOn (fun x => U x + -TreeR.ofQ (V x)) F ≤ TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))))
    (hW : ∀ F, NodupL F → omegaRealEnergyOn (fun x => U x + -TreeR.ofQ (W x)) F ≤ TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k)))) :
    omegaEnergyBound TreeN.zero (fun x => V x + -W x) (eps k) := by
  intro F hF
  have hf : (fun x => TreeR.ofQ (V x + -W x)) =
      (fun x => -(U x + -TreeR.ofQ (V x)) + (U x + -TreeR.ofQ (W x))) := by
    funext x
    rw [TreeR.ofQ_add,TreeR.ofQ_neg,neg_add,neg_neg,add_comm (-U x) (TreeR.ofQ (V x)),CRing.sub_add_sub]
  have ht := omegaRealEnergyOn_triangle (fun x => -(U x + -TreeR.ofQ (V x)))
    (fun x => U x + -TreeR.ofQ (W x)) F
  rw [← hf,omegaRealEnergyOn_ofQ,omegaRealEnergyOn_neg] at ht
  have hb := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hV F hF))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hW F hF))
  rw [omegaRealFourEps_shift k] at hb
  exact TreeR.le_of_ofQ_le (TreeR.le_trans ht hb)

theorem omegaSelectedRealDense_vanish (root anchor : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (U : OmegaNode TreeN.zero → TreeR QStar)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : U anchor = 𝟘)
    (h : OmegaSelectedRealDense root cs U)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs) :
    ∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
      (∀ v, InL v S → OmegaSelectedDescendant root cs v) ∧
      ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → TreeR.RClose (U v) 𝟘 (eps k) := by
  intro k
  let l := TreeN.succ k
  let j := TreeN.succ (TreeN.succ (l+l))
  obtain ⟨V,hV,hVE⟩ := h j
  obtain ⟨_,_,S,hS,hzero⟩ := (omegaFiniteCoMoving_intrinsic_iff root cs hcs V).mp hV
  refine ⟨S,hS,?_⟩
  intro v hv hn
  obtain ⟨W,hW,hWE,hp⟩ := omegaSelectedRealDense_walkApprox root cs U h v anchor l j
  have hWa := ((omegaFiniteCoMoving_intrinsic_iff root cs hcs W).mp hW).1 anchor ha
  simp only [hz,hWa,TreeR.ofQ_zero,neg_zero,add_zero] at hp
  have hp' := omegaRealClose_translate _ _ (TreeR.ofQ (W v)) (eps l) hp
  rw [LocalStar.sub_add_cancel',zero_add] at hp'
  have hE := omegaSelectedRealDense_pairBound U W V (l+l) hWE hVE
  have hq := omegaFiniteSelectedVariation_difference_square root v cs hcs W V hW hV hv c d hne hc hd (eps (l+l)) hE
  rw [hzero v hv hn,neg_zero,add_zero,eps_add l l] at hq
  have hw := Energy.abs_le_of_sq_le (eps_nonneg l) hq
  have hw' : TreeR.RClose (TreeR.ofQ (W v)) 𝟘 (eps l) := by
    change TreeR.RClose (TreeR.ofQ (W v)) (TreeR.ofQ (𝟘 : QStar)) (eps l)
    apply TreeR.rclose_ofQ
    rw [neg_zero,add_zero]
    exact hw
  have hh := TreeR.rclose_trans hp' hw'
  rw [eps_succ_add] at hh
  exact hh

theorem omegaSelectedRealDense_tail (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (h : OmegaSelectedRealDense root cs U) :
    ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero),
      NodupL A ∧ OmegaRealPrimitiveExteriorBound U A (eps k) := by
  intro k
  obtain ⟨V,hV,hE⟩ := h k
  obtain ⟨moves,_,he⟩ := hV
  obtain ⟨S,hS⟩ := omegaFiniteCoMoving_finiteGradient moves
  let A := FTree.dedupL S
  refine ⟨A,FTree.nodup_dedupL S,?_⟩
  intro F hF
  change SComplex.sumRL F (omegaRealPrimitiveExteriorCost U A) ≤ TreeR.ofQ (eps (K := QStar) k)
  refine TreeR.le_trans (SComplex.sumRL_le F ?_) (hE F hF)
  intro e _
  unfold omegaRealPrimitiveExteriorCost
  cases hm : memB e A with
  | true =>
    change (𝟘 : TreeR QStar) ≤ omegaRealEdgeCost (fun v => U v + -TreeR.ofQ (V v)) e
    exact omegaReal_square_nonneg _
  | false =>
    have hn : ¬ InL e S := fun hs => by
      have ht := (memB_iff e A).mpr ((FTree.mem_dedupL S e).mpr hs)
      rw [hm] at ht
      cases ht
    have hd : omegaEdgeDrop TreeN.zero V e = 𝟘 := by rw [he]; exact hS e hn
    change omegaRealEdgeCost U e ≤ omegaRealEdgeCost (fun v => U v + -TreeR.ofQ (V v)) e
    unfold omegaRealEdgeCost
    rw [omegaRealEdgeDrop_sub,omegaRealEdgeDrop_ofQ,hd,TreeR.ofQ_zero,neg_zero,add_zero]
    exact TreeR.le_refl _

theorem omegaSelectedRealDense_iff_intrinsic (root anchor : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : OmegaNode TreeN.zero → TreeR QStar)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : U anchor = 𝟘)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs) :
    OmegaSelectedRealDense root cs U ↔ OmegaSelectedRealIntrinsic root cs U := by
  constructor
  · intro h
    exact ⟨omegaSelectedRealDense_exterior root anchor cs hcs U ha hz h,
      omegaSelectedRealDense_sideConstant root cs hcs U h,
      omegaSelectedRealDense_vanish root anchor cs hcs U ha hz h c d hne hc hd,
      omegaSelectedRealDense_tail root cs U h⟩
  · intro ⟨hout,hside,hvanish,htail⟩
    exact omegaRealSelected_rational_dense root cs hcs U hout hside hvanish htail


theorem omegaSelectedRealDense_bounded (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (h : OmegaSelectedRealDense root cs U) :
    OmegaRealBoundedEnergy U := by
  obtain ⟨V,hV,hE⟩ := h TreeN.zero
  obtain ⟨B,hB⟩ := omegaFiniteSelectedVariation_bounded root cs V hV
  refine ⟨omegaRealTwo * TreeR.ofQ (eps (K := QStar) TreeN.zero) + omegaRealTwo * TreeR.ofQ B,?_⟩
  intro F hF
  have hf : U = fun v => (U v + -TreeR.ofQ (V v)) + TreeR.ofQ (V v) := by
    funext v
    rw [LocalStar.sub_add_cancel']
  have ht := omegaRealEnergyOn_triangle (fun v => U v + -TreeR.ofQ (V v)) (fun v => TreeR.ofQ (V v)) F
  rw [← hf,omegaRealEnergyOn_ofQ] at ht
  exact TreeR.le_trans ht (TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hE F hF))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (TreeR.ofQ_le_ofQ (hB F hF))))

theorem omegaSelectedVariationTracked_realDense (root anchor : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n))
    (hμ : OmegaGeneralEnergyCauchy U μ) (ha : ¬ OmegaInCone TreeN.zero root anchor) :
    OmegaSelectedRealDense root cs (omegaGeneralLimitPotential U μ hμ anchor) := by
  intro k
  let n := μ k
  refine ⟨U n,hU n,?_⟩
  intro F hF
  have ht := omegaSelectedVariationTracked_strongEnergy root anchor cs U μ hU hμ k n (TreeN.le_refl _) F hF
  change omegaRealEnergyOn (fun v => omegaGeneralLimitPotential U μ hμ anchor v +
    -(TreeR.ofQ (U n v) + -TreeR.ofQ (U n anchor))) F ≤ _ at ht
  have hz := ((omegaFiniteCoMoving_intrinsic_iff root cs hcs (U n)).mp (hU n)).1 anchor ha
  simp only [hz,TreeR.ofQ_zero,neg_zero,add_zero] at ht
  exact ht

end Rootless
end LocalStar
