import Rootless_Global.G380ClosedVariationProbeGap
import Rootless_Global.G381RealEnergyPerturbation
import Rootless_Global.G372LocalizedSectorCapacity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaSelectedRealDense_regular_capacity_probe
    (root anchor v : OmegaNode TreeN.zero) (b : TreeN)
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices b) V)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : V anchor = 𝟘)
    (hv : OmegaSelectedDescendant root (omegaSelectedChildIndices b) v) (k : TreeN) :
    ∃ H : List (OmegaOrientedEdge TreeN.zero), NodupL H ∧
      TreeR.ofQ (natCast (TreeN.succ b) + -𝟙 : QStar) * (V v * V v) ≤
        omegaRealEnergyOn V H + TreeR.ofQ (eps (K := QStar) k) := by
  let p : QStar := natCast (TreeN.succ b) + -𝟙
  have hp : 𝟘 ≤ p := by
    change (𝟘 : QStar) ≤ (𝟙 + natCast b) + -𝟙
    rw [add_right_comm, add_neg_cancel, zero_add]
    exact natCast_nonneg b
  obtain ⟨B,hB⟩ := omegaSelectedRealDense_bounded root (omegaSelectedChildIndices b) V hV
  obtain ⟨N,hN⟩ := TreeR.archimedean B
  let M : QStar := natCast N
  have hM : 𝟘 ≤ M := natCast_nonneg N
  let l := TreeN.succ k
  obtain ⟨j,hj⟩ := omegaRealEnergyOn_perturbation_uniform M hM l
  obtain ⟨s,hs⟩ := omegaRational_scaled_eps p hp l
  obtain ⟨i,hi⟩ := omegaRealSquare_approx_from_close (V v) s
  obtain ⟨Z,hZ,hErr,hclose⟩ := omegaSelectedRealDense_walkApprox root (omegaSelectedChildIndices b)
    V hV v anchor i j
  have hZa := ((omegaFiniteCoMoving_intrinsic_iff root (omegaSelectedChildIndices b)
    (omegaSelectedChildIndices_nodup b) Z).mp hZ).1 anchor ha
  simp only [hz,hZa,TreeR.ofQ_zero,neg_zero,add_zero] at hclose
  have hnear := omegaRealClose_translate _ _ (TreeR.ofQ (Z v)) (eps i) hclose
  rw [LocalStar.sub_add_cancel', zero_add] at hnear
  have hsquare := hi (TreeR.ofQ (Z v)) hnear
  have hscaled := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ hp) hsquare
  rw [left_distrib, ← TreeR.ofQ_mul (Z v) (Z v),
    ← TreeR.ofQ_mul p (Z v * Z v), ← TreeR.ofQ_mul p (eps (K := QStar) s)] at hscaled
  have hscalar : TreeR.ofQ p * (V v * V v) ≤
      TreeR.ofQ (p * (Z v * Z v)) + TreeR.ofQ (eps (K := QStar) l) := by
    exact TreeR.le_trans hscaled (TreeR.add_le_add_left _ (TreeR.ofQ_le_ofQ hs))
  have hfinite : omegaFiniteGradient TreeN.zero Z := by
    obtain ⟨moves,_,he⟩ := hZ
    rw [he]
    exact omegaFiniteCoMoving_finiteGradient moves
  obtain ⟨S,hS⟩ := hfinite
  let H := FTree.dedupL S
  have hH : NodupL H := FTree.nodup_dedupL _
  have hcap := omegaFiniteSelectedVariation_regular_capacity root v b Z hZ hv
    (omegaEnergyOn TreeN.zero Z H) (omegaFiniteGradient_energyBound TreeN.zero Z S hS)
  let A : OmegaNode TreeN.zero → TreeR QStar := fun x => TreeR.ofQ (Z x)
  have hErr' : omegaRealEnergyOn (fun x => A x + -V x) H ≤ TreeR.ofQ (eps (K := QStar) j) := by
    have he : (fun x => A x + -V x) = (fun x => -(V x + -A x)) := by
      funext x
      rw [neg_add, neg_neg, add_comm]
    rw [he, omegaRealEnergyOn_neg]
    exact hErr H hH
  have hM' : omegaRealEnergyOn V H ≤ TreeR.ofQ M :=
    TreeR.le_trans (hB H hH) (TreeR.le_of_lt hN)
  have hcomp := hj A V H hM' hErr'
  change omegaRealEnergyOn (fun x => TreeR.ofQ (Z x)) H ≤ _ at hcomp
  rw [omegaRealEnergyOn_ofQ] at hcomp
  have hmid := TreeR.le_trans (TreeR.ofQ_le_ofQ hcap) hcomp
  have ht := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) l)) hmid
  rw [add_assoc _ (TreeR.ofQ (eps (K := QStar) l)) (TreeR.ofQ (eps (K := QStar) l)),
    ← TreeR.ofQ_add (eps (K := QStar) l) (eps (K := QStar) l), eps_succ_add] at ht
  exact ⟨H,hH,TreeR.le_trans hscalar ht⟩

theorem omegaSelectedRealDense_regular_capacity_bound
    (root anchor v : OmegaNode TreeN.zero) (b : TreeN)
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices b) V)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : V anchor = 𝟘)
    (hv : OmegaSelectedDescendant root (omegaSelectedChildIndices b) v)
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M) :
    TreeR.ofQ (natCast (TreeN.succ b) + -𝟙 : QStar) * (V v * V v) ≤ M := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨H,hH,hcap⟩ := omegaSelectedRealDense_regular_capacity_probe root anchor v b V hV ha hz hv k
  exact TreeR.le_trans hcap (TreeR.add_le_add_right _ (hM H hH))

theorem omegaBalancedSide_denseVariation_capacityGap
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => amplitude c.idx) = 𝟘)
    (root anchor v : OmegaNode TreeN.zero) (V : OmegaNode TreeN.zero → TreeR QStar)
    (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hz : V anchor = 𝟘)
    (hv : OmegaSelectedDescendant root (omegaSelectedChildIndices (TreeN.succ b)) v) (k : TreeN) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      (omegaBalancedSideEnergySupData b z label hl amplitude).sup +
        TreeR.ofQ (natCast (TreeN.succ (TreeN.succ b)) + -𝟙 : QStar) * (V v * V v) ≤
      omegaRealEnergyOn (fun x => TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label amplitude x) + V x) F +
        TreeR.ofQ (eps (K := QStar) k) := by
  let l := TreeN.succ k
  obtain ⟨H,hH,hcap⟩ := omegaSelectedRealDense_regular_capacity_probe root anchor v (TreeN.succ b) V hV ha hz hv l
  obtain ⟨F,hF,hgap⟩ := omegaBalancedSide_denseVariation_probeGap b z label hl amplitude hbal root V hV H hH l
  have hb := TreeR.add_le_add_left (omegaBalancedSideEnergySupData b z label hl amplitude).sup hcap
  rw [← add_assoc] at hb
  have hc := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) l)) hgap
  rw [add_assoc _ (TreeR.ofQ (eps (K := QStar) l)) (TreeR.ofQ (eps (K := QStar) l)),
    ← TreeR.ofQ_add (eps (K := QStar) l) (eps (K := QStar) l), eps_succ_add] at hc
  exact ⟨F,hF,TreeR.le_trans hb hc⟩

theorem omegaBalancedSide_denseVariation_unique_under_upper
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => amplitude c.idx) = 𝟘)
    (root anchor : OmegaNode TreeN.zero) (V : OmegaNode TreeN.zero → TreeR QStar)
    (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (hz : V anchor = 𝟘)
    (hUpper : ∀ F, NodupL F →
      omegaRealEnergyOn (fun x => TreeR.ofQ (omegaBalancedSidePotential (TreeN.succ b) z label amplitude x) + V x) F ≤
        (omegaBalancedSideEnergySupData b z label hl amplitude).sup) : ∀ x, V x = 𝟘 := by
  let E := (omegaBalancedSideEnergySupData b z label hl amplitude).sup
  have hzero : OmegaRealZeroEnergy V := by
    intro H hH
    have h : E + omegaRealEnergyOn V H ≤ E := by
      apply TreeR.le_of_forall_le_add_eps
      intro k
      obtain ⟨F,hF,hgap⟩ := omegaBalancedSide_denseVariation_probeGap b z label hl amplitude hbal root V hV H hH k
      exact TreeR.le_trans hgap (TreeR.add_le_add_right _ (hUpper F hF))
    have hh := TreeR.add_le_add_left (-E) h
    rw [← add_assoc, neg_add_cancel, zero_add] at hh
    exact hh
  intro x
  rw [(omegaRealZeroEnergy_iff_constant V anchor).mp hzero x, hz]

end Rootless
end LocalStar
