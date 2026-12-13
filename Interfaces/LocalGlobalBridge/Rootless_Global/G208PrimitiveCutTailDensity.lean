import Rootless_Global.G0j43TrackedRationalEnergyBridge
import Rootless_Global.G51FiniteCutTraceReduction
import Rootless_Global.G112FiniteGradientFreeResponse
import Rootless_Global.G78BranchKey

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaPrimitiveExteriorCost
    (U : OmegaNode TreeN.zero → QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) : QStar :=
  if memB e A then 𝟘 else omegaEdgeCost TreeN.zero U e

def OmegaPrimitiveExteriorBound
    (U : OmegaNode TreeN.zero → QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (r : QStar) : Prop :=
  ∀ F, NodupL F → sumL F (omegaPrimitiveExteriorCost U A) ≤ r

theorem omegaCutDifference_cost_le
    (anchor : OmegaNode TreeN.zero)
    (A B C : List (OmegaOrientedEdge TreeN.zero))
    (hB : NodupL B) (hC : NodupL C)
    (hAB : ∀ e, InL e A → InL e B)
    (hAC : ∀ e, InL e A → InL e C)
    (U : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeCost TreeN.zero
      (fun v => omegaFiniteCutTruncation anchor B U v +
        -omegaFiniteCutTruncation anchor C U v) e ≤
      omegaPrimitiveExteriorCost U A e := by
  unfold omegaPrimitiveExteriorCost omegaEdgeCost
  rw [omegaEdgeDrop_sub_potentials]
  cases hA : memB e A with
  | true =>
    have heA := (memB_iff e A).mp hA
    simp only [ite_true]
    rw [omegaFiniteCutTruncation_drop_inside anchor B hB U e (hAB e heA),
      omegaFiniteCutTruncation_drop_inside anchor C hC U e (hAC e heA),
      add_neg_cancel, zero_mul]
    exact TOField.le_refl _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hb : memB e B with
    | true =>
      have heB := (memB_iff e B).mp hb
      rw [omegaFiniteCutTruncation_drop_inside anchor B hB U e heB]
      cases hc : memB e C with
      | true =>
        have heC := (memB_iff e C).mp hc
        rw [omegaFiniteCutTruncation_drop_inside anchor C hC U e heC,
          add_neg_cancel, zero_mul]
        exact mul_self_nonneg _
      | false =>
        have heC := (memB_false_iff e C).mp hc
        rw [omegaFiniteCutTruncation_drop_outside anchor C U e heC, neg_zero, add_zero]
        exact TOField.le_refl _
    | false =>
      have heB := (memB_false_iff e B).mp hb
      rw [omegaFiniteCutTruncation_drop_outside anchor B U e heB]
      cases hc : memB e C with
      | true =>
        have heC := (memB_iff e C).mp hc
        rw [omegaFiniteCutTruncation_drop_inside anchor C hC U e heC,
          zero_add, neg_mul_neg]
        exact TOField.le_refl _
      | false =>
        have heC := (memB_false_iff e C).mp hc
        rw [omegaFiniteCutTruncation_drop_outside anchor C U e heC,
          neg_zero, add_zero, zero_mul]
        exact mul_self_nonneg _

theorem omegaCutDifference_energyBound_of_tail
    (anchor : OmegaNode TreeN.zero)
    (A B C : List (OmegaOrientedEdge TreeN.zero))
    (hB : NodupL B) (hC : NodupL C)
    (hAB : ∀ e, InL e A → InL e B)
    (hAC : ∀ e, InL e A → InL e C)
    (U : OmegaNode TreeN.zero → QStar) (r : QStar)
    (htail : OmegaPrimitiveExteriorBound U A r) :
    omegaEnergyBound TreeN.zero
      (fun v => omegaFiniteCutTruncation anchor B U v +
        -omegaFiniteCutTruncation anchor C U v) r := by
  intro F hF
  exact TOField.le_trans
    (sumL_le (fun e _ => omegaCutDifference_cost_le anchor A B C hB hC hAB hAC U e))
    (htail F hF)


theorem omegaCutError_energy_eq_exterior
    (anchor : OmegaNode TreeN.zero)
    (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (fun v => U v + -omegaFiniteCutTruncation anchor A U v) F =
      sumL F (omegaPrimitiveExteriorCost U A) := by
  unfold omegaEnergyOn
  apply sumL_congr
  intro e _
  unfold omegaEdgeCost omegaPrimitiveExteriorCost
  rw [omegaEdgeDrop_sub_potentials]
  cases h : memB e A with
  | true =>
    simp only [ite_true]
    rw [omegaFiniteCutTruncation_drop_inside anchor A hA U e ((memB_iff e A).mp h),
      add_neg_cancel, zero_mul]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [omegaFiniteCutTruncation_drop_outside anchor A U e ((memB_false_iff e A).mp h),
      neg_zero, add_zero]
    rfl

theorem omegaCutError_energyBound_of_tail
    (anchor : OmegaNode TreeN.zero)
    (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (U : OmegaNode TreeN.zero → QStar) (r : QStar)
    (htail : OmegaPrimitiveExteriorBound U A r) :
    omegaEnergyBound TreeN.zero
      (fun v => U v + -omegaFiniteCutTruncation anchor A U v) r := by
  intro F hF
  rw [omegaCutError_energy_eq_exterior anchor A hA U F]
  exact htail F hF

theorem omegaPrimitiveExteriorCost_mono
    (U : OmegaNode TreeN.zero → QStar)
    (A B : List (OmegaOrientedEdge TreeN.zero))
    (hAB : ∀ e, InL e A → InL e B) (e : OmegaOrientedEdge TreeN.zero) :
    omegaPrimitiveExteriorCost U B e ≤ omegaPrimitiveExteriorCost U A e := by
  unfold omegaPrimitiveExteriorCost
  cases ha : memB e A with
  | true =>
    have hb : memB e B = true := (memB_iff e B).mpr (hAB e ((memB_iff e A).mp ha))
    rw [hb]
    exact TOField.le_refl _
  | false =>
    cases hb : memB e B with
    | true =>
      simp only [ite_true, Bool.false_eq_true, ite_false]
      unfold omegaEdgeCost
      exact mul_self_nonneg _
    | false => exact TOField.le_refl _

theorem omegaPrimitiveExteriorBound_mono
    (U : OmegaNode TreeN.zero → QStar)
    (A B : List (OmegaOrientedEdge TreeN.zero))
    (hAB : ∀ e, InL e A → InL e B) (r : QStar)
    (htail : OmegaPrimitiveExteriorBound U A r) :
    OmegaPrimitiveExteriorBound U B r := by
  intro F hF
  exact TOField.le_trans (sumL_le (fun e _ => omegaPrimitiveExteriorCost_mono U A B hAB e))
    (htail F hF)

def OmegaPrimitiveCutTailMod
    (U : OmegaNode TreeN.zero → QStar)
    (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero))
    (μ : TreeN → TreeN) : Prop :=
  ∀ k, OmegaPrimitiveExteriorBound U (cuts (μ k)) (eps (K := QStar) k)

theorem omegaPrimitiveCutTailMod_generalEnergyCauchy
    (anchor : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero))
    (hnodup : ∀ n, NodupL (cuts n))
    (hnested : ∀ n m, TreeN.PathLE n m → ∀ e, InL e (cuts n) → InL e (cuts m))
    (μ : TreeN → TreeN) (htail : OmegaPrimitiveCutTailMod U cuts μ) :
    OmegaGeneralEnergyCauchy (fun n => omegaFiniteCutTruncation anchor (cuts n) U) μ := by
  intro k n m hn hm
  exact omegaCutDifference_energyBound_of_tail anchor (cuts (μ k)) (cuts n) (cuts m)
    (hnodup n) (hnodup m) (hnested (μ k) n hn) (hnested (μ k) m hm) U _ (htail k)


theorem omegaPrimitiveCutTailMod_strongError
    (anchor : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero))
    (hnodup : ∀ n, NodupL (cuts n))
    (hnested : ∀ n m, TreeN.PathLE n m → ∀ e, InL e (cuts n) → InL e (cuts m))
    (μ : TreeN → TreeN) (htail : OmegaPrimitiveCutTailMod U cuts μ)
    (k n : TreeN) (hn : TreeN.PathLE (μ k) n) :
    omegaEnergyBound TreeN.zero
      (fun v => U v + -omegaFiniteCutTruncation anchor (cuts n) U v) (eps (K := QStar) k) := by
  apply omegaCutError_energyBound_of_tail anchor (cuts n) (hnodup n) U _
  exact omegaPrimitiveExteriorBound_mono U (cuts (μ k)) (cuts n)
    (hnested (μ k) n hn) _ (htail k)

def omegaPrimitiveCutTrackedData
    (anchor : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero))
    (hnodup : ∀ n, NodupL (cuts n))
    (hnested : ∀ n m, TreeN.PathLE n m → ∀ e, InL e (cuts n) → InL e (cuts m))
    (μ : TreeN → TreeN) (htail : OmegaPrimitiveCutTailMod U cuts μ) :
    OmegaTrackedRationalEnergyData where
  potential := fun n => omegaFiniteCutTruncation anchor (cuts n) U
  modulus := μ
  cauchy := omegaPrimitiveCutTailMod_generalEnergyCauchy anchor U cuts hnodup hnested μ htail
  bounded := fun n => ⟨omegaEnergyOn TreeN.zero U (cuts n),
    omegaFiniteCutTruncation_globalBound anchor (cuts n) (hnodup n) U⟩


theorem omegaPrimitiveCutTruncation_freeResponse
    (anchor : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ vs E, InL anchor vs ∧
      OmegaFiniteFreeResponse vs (omegaFiniteCutTruncation anchor A U)
        (omegaFiniteCutTruncation anchor A U) E := by
  apply omegaFiniteGradient_nonemptyFreeResponse anchor
  exact ⟨A, omegaFiniteCutTruncation_drop_outside anchor A U⟩

def omegaMovingPrimitiveCut (v : OmegaNode TreeN.zero) (n : TreeN) :
    OmegaNode TreeN.zero → QStar := omegaPrimitiveCutPotential v n 𝟘 𝟙

theorem omegaMovingPrimitiveCut_eventually_zero
    (v x : OmegaNode TreeN.zero) :
    ∃ N : TreeN, ∀ n, TreeN.PathLE N n → omegaMovingPrimitiveCut v n x = 𝟘 := by
  cases hk : omegaBranchKey v x with
  | center =>
    refine ⟨TreeN.zero, ?_⟩
    intro n _
    apply omegaPrimitiveCutPotential_outside
    intro hc
    have hh := (omegaBranchKey_child_iff_cone v x n).mpr hc
    rw [hk] at hh
    cases hh
  | parent =>
    refine ⟨TreeN.zero, ?_⟩
    intro n _
    apply omegaPrimitiveCutPotential_outside
    intro hc
    have hh := (omegaBranchKey_child_iff_cone v x n).mpr hc
    rw [hk] at hh
    cases hh
  | child c =>
    refine ⟨TreeN.succ c, ?_⟩
    intro n hn
    apply omegaPrimitiveCutPotential_outside
    intro hc
    have hh := (omegaBranchKey_child_iff_cone v x n).mpr hc
    rw [hk] at hh
    have hcn : c = n := OmegaBranchKey.child.inj hh
    subst n
    exact (TreeN.not_lt_of_le hn) (TreeN.lt_succ_self c)

theorem omegaMovingPrimitiveCut_not_energyCauchy
    (v : OmegaNode TreeN.zero) :
    ¬ ∃ μ, OmegaGeneralEnergyCauchy (omegaMovingPrimitiveCut v) μ := by
  intro h
  obtain ⟨μ, hμ⟩ := h
  let k := TreeN.succ TreeN.zero
  let n := μ k
  let m := TreeN.succ n
  have hn : TreeN.PathLE (μ k) n := TreeN.le_refl _
  have hm : TreeN.PathLE (μ k) m := TreeN.le_of_lt (TreeN.lt_succ_self n)
  have hb := hμ k n m hn hm
  have he : (v,n) ≠ (v,m) := by
    intro hh
    have heq : n = m := congrArg Prod.snd hh
    exact (TreeN.ne_of_lt (TreeN.lt_succ_self n)) heq
  have hc := omegaEnergyBound_edge TreeN.zero
    (fun x => omegaMovingPrimitiveCut v n x + -omegaMovingPrimitiveCut v m x)
    (eps (K := QStar) k) hb (v,n)
  unfold omegaEdgeCost at hc
  rw [omegaEdgeDrop_sub_potentials] at hc
  change (omegaEdgeDrop TreeN.zero (omegaPrimitiveCutPotential v n 𝟘 𝟙) (v,n) +
    -omegaEdgeDrop TreeN.zero (omegaPrimitiveCutPotential v m 𝟘 𝟙) (v,n)) *
    (omegaEdgeDrop TreeN.zero (omegaPrimitiveCutPotential v n 𝟘 𝟙) (v,n) +
    -omegaEdgeDrop TreeN.zero (omegaPrimitiveCutPotential v m 𝟘 𝟙) (v,n)) ≤ _ at hc
  rw [omegaPrimitiveCutPotential_drop, omegaPrimitiveCutPotential_noExterior v m 𝟘 𝟙 (v,n) he,
    neg_zero, add_zero, zero_add, neg_mul_neg, one_mul] at hc
  have hlt : eps (K := QStar) k < 𝟙 := by
    change eps (K := QStar) (TreeN.succ TreeN.zero) < 𝟙
    rw [← eps_zero (K := QStar)]
    exact eps_succ_lt TreeN.zero
  exact TOField.lt_irrefl _ (TOField.lt_of_lt_of_le hlt hc)

end Rootless
end LocalStar
