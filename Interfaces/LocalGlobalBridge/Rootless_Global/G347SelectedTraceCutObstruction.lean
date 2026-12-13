import Rootless_Global.G346SelectedSubtreeTrace
import Rootless_Global.G266PrimitiveSectorLevels
import Rootless_Global.G49FiniteCutQuadraticEnergy
import Rootless_Global.G234BalancedCurrentApproximation

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaRootConeIndicator (root : OmegaNode TreeN.zero) :
    OmegaNode TreeN.zero → QStar :=
  omegaPrimitiveCutPotential (omegaParent TreeN.zero root)
    (omegaIncoming TreeN.zero root) 𝟘 𝟙

theorem omegaRootConeIndicator_selectedRay
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (ρ : OmegaForwardRay TreeN.zero)
    (hρ : OmegaSelectedForwardRay root cs ρ) (n : TreeN) :
    omegaRootConeIndicator root (omegaForwardVertex ρ n) = 𝟙 := by
  unfold omegaRootConeIndicator
  apply omegaPrimitiveCutPotential_inside
  rw [omegaStep_parent]
  exact omegaSelectedDescendant_inCone root cs _
    (omegaSelectedForwardRay_descendant root cs ρ hρ n)

theorem omegaRootConeIndicator_not_selectedRayVanishes
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (ρ : OmegaForwardRay TreeN.zero)
    (hρ : OmegaSelectedForwardRay root cs ρ) :
    ¬ OmegaVanishesAlong (omegaRootConeIndicator root)
      (fun n => omegaForwardVertex ρ n) := by
  intro h
  obtain ⟨N, hN⟩ := h (TreeN.succ TreeN.zero)
  have hle := hN N (TreeN.le_refl N)
  rw [omegaRootConeIndicator_selectedRay root cs ρ hρ N,
    abs_of_zero_le (le_of_lt (zero_lt_one : (𝟘 : QStar) < 𝟙))] at hle
  have hlt : eps (K := QStar) (TreeN.succ TreeN.zero) < 𝟙 := by
    rw [← eps_zero]
    exact eps_succ_lt TreeN.zero
  exact TOField.not_lt_of_le hle hlt

theorem omegaRootConeIndicator_exact_energy (root : OmegaNode TreeN.zero) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaRootConeIndicator root) 𝟙 := by
  constructor
  · have h := omegaPrimitiveCutPotential_energyBound
      (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) 𝟘 𝟙
    rw [zero_add, neg_mul_neg, one_mul] at h
    exact h

  · intro M hM
    have h := omegaEnergyBound_edge TreeN.zero (omegaRootConeIndicator root) M hM
      (omegaParent TreeN.zero root, omegaIncoming TreeN.zero root)
    unfold omegaRootConeIndicator at h
    change (omegaEdgeDrop TreeN.zero
      (omegaPrimitiveCutPotential (omegaParent TreeN.zero root)
        (omegaIncoming TreeN.zero root) 𝟘 𝟙)
      (omegaParent TreeN.zero root, omegaIncoming TreeN.zero root)) *
      (omegaEdgeDrop TreeN.zero
      (omegaPrimitiveCutPotential (omegaParent TreeN.zero root)
        (omegaIncoming TreeN.zero root) 𝟘 𝟙)
      (omegaParent TreeN.zero root, omegaIncoming TreeN.zero root)) ≤ M at h
    rw [omegaPrimitiveCutPotential_drop, zero_add, neg_mul_neg, one_mul] at h
    exact h


def omegaRayDyadicCutCoefficients (ρ : OmegaForwardRay TreeN.zero) (k : TreeN) :
    List (OmegaOrientedEdge TreeN.zero × QStar) :=
  mapL (fun n => ((omegaForwardVertex ρ n, ρ.labels n), eps (K := QStar) k))
    (omegaChildPrefix (twoPow k))

def omegaRayDyadicCutPotential (ρ : OmegaForwardRay TreeN.zero) (k : TreeN) :
    OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum 𝟘 (omegaRayDyadicCutCoefficients ρ k)

theorem omegaRayDyadicCutCoefficients_edges (ρ : OmegaForwardRay TreeN.zero) (k : TreeN) :
    mapL Prod.fst (omegaRayDyadicCutCoefficients ρ k) =
      mapL (fun n => (omegaForwardVertex ρ n, ρ.labels n))
        (omegaChildPrefix (twoPow k)) := by
  unfold omegaRayDyadicCutCoefficients
  generalize omegaChildPrefix (twoPow k) = ns
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change (omegaForwardVertex ρ n, ρ.labels n) :: _ =
      (omegaForwardVertex ρ n, ρ.labels n) :: _
    rw [ih]

theorem omegaRayDyadicCutCoefficients_nodup (ρ : OmegaForwardRay TreeN.zero) (k : TreeN) :
    NodupL (mapL Prod.fst (omegaRayDyadicCutCoefficients ρ k)) := by
  rw [omegaRayDyadicCutCoefficients_edges]
  apply sectorNodupMap
  · intro a b h
    exact omegaForwardVertex_injective ρ (congrArg Prod.fst h)
  · exact omegaChildPrefix_nodup _

theorem omegaRayDyadicCutPotential_energyOn (ρ : OmegaForwardRay TreeN.zero) (k : TreeN) :
    omegaEnergyOn TreeN.zero (omegaRayDyadicCutPotential ρ k)
      (mapL Prod.fst (omegaRayDyadicCutCoefficients ρ k)) = eps (K := QStar) k := by
  unfold omegaRayDyadicCutPotential
  rw [omegaFiniteCutSum_energyOn_exact 𝟘 _ (omegaRayDyadicCutCoefficients_nodup ρ k)]
  unfold omegaRayDyadicCutCoefficients
  rw [sectorSumMap]
  change sumL (omegaChildPrefix (twoPow k))
    (fun _ => eps (K := QStar) k * eps (K := QStar) k) = _
  rw [omegaFiniteSumConstant, omegaChildPrefix_count,
    ← mul_assoc, natCast_twoPow_mul_eps, one_mul]

theorem omegaRayDyadicCutPotential_exact_energy (ρ : OmegaForwardRay TreeN.zero) (k : TreeN) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaRayDyadicCutPotential ρ k) (eps (K := QStar) k) := by
  let S := mapL Prod.fst (omegaRayDyadicCutCoefficients ρ k)
  have hs : ∀ e, ¬ InL e S → omegaEdgeDrop TreeN.zero (omegaRayDyadicCutPotential ρ k) e = 𝟘 :=
    omegaFiniteCutSum_noExterior 𝟘 (omegaRayDyadicCutCoefficients ρ k)
  have h := omegaExactPrimitiveEnergy_of_support TreeN.zero (omegaRayDyadicCutPotential ρ k) S hs
  have he : omegaEnergyOn TreeN.zero (omegaRayDyadicCutPotential ρ k) (FTree.dedupL S) =
      omegaEnergyOn TreeN.zero (omegaRayDyadicCutPotential ρ k) S := by
    exact omegaEnergyOn_perm TreeN.zero _ _ _ (FTree.nodup_dedupL S)
      (omegaRayDyadicCutCoefficients_nodup ρ k) (FTree.mem_dedupL S)
  rw [he, omegaRayDyadicCutPotential_energyOn] at h
  exact h

theorem omegaForwardVertex_cone_of_le (ρ : OmegaForwardRay TreeN.zero)
    (i j : TreeN) (hij : TreeN.PathLE i j) :
    OmegaInCone TreeN.zero (omegaForwardVertex ρ i) (omegaForwardVertex ρ j) := by
  obtain ⟨d, hd⟩ := TreeN.exists_of_le hij
  rw [hd]
  clear hd hij j
  induction d with
  | nil =>
    change OmegaInCone TreeN.zero (omegaForwardVertex ρ i)
      (omegaForwardVertex ρ (i + TreeN.zero))
    rw [TreeN.add_zero]
    exact ⟨[], rfl⟩
  | cons t d ih =>
    rw [UnaryPath.cons_eq_extend t d, TreeN.add_succ]
    change OmegaInCone TreeN.zero (omegaForwardVertex ρ i)
      (omegaRayVertex TreeN.zero ρ.origin ρ.labels (TreeN.succ (i + d)))
    rw [omegaRayVertex_succ]
    exact omega_inCone_step TreeN.zero _ _ _ ih

theorem omegaRayDyadicCutPotential_tail_one (ρ : OmegaForwardRay TreeN.zero)
    (k n : TreeN) (hn : TreeN.PathLE (twoPow k) n) :
    omegaRayDyadicCutPotential ρ k (omegaForwardVertex ρ n) = 𝟙 := by
  unfold omegaRayDyadicCutPotential omegaFiniteCutSum omegaRayDyadicCutCoefficients
  rw [sectorSumMap]
  have hs : sumL (omegaChildPrefix (twoPow k))
      (fun i => omegaPrimitiveCutPotential (omegaForwardVertex ρ i) (ρ.labels i)
        𝟘 (eps (K := QStar) k) (omegaForwardVertex ρ n)) =
      sumL (omegaChildPrefix (twoPow k)) (fun _ => eps (K := QStar) k) := by
    apply sumL_congr
    intro i hi
    apply omegaPrimitiveCutPotential_inside
    have hle := TreeN.le_trans (TreeN.succ_le_of_lt (omegaChildPrefix_lt (twoPow k) i hi)) hn
    have hc := omegaForwardVertex_cone_of_le ρ (TreeN.succ i) n hle
    change OmegaInCone TreeN.zero
      (omegaRayVertex TreeN.zero ρ.origin ρ.labels (TreeN.succ i)) _ at hc
    rw [omegaRayVertex_succ] at hc
    exact hc
  rw [hs, zero_add, omegaFiniteSumConstant, omegaChildPrefix_count, natCast_twoPow_mul_eps]

theorem omegaRayDyadicCutPotential_not_vanishes (ρ : OmegaForwardRay TreeN.zero)
    (k : TreeN) : ¬ OmegaVanishesAlong (omegaRayDyadicCutPotential ρ k)
      (fun n => omegaForwardVertex ρ n) := by
  intro h
  obtain ⟨N, hN⟩ := h (TreeN.succ TreeN.zero)
  let m := TreeN.maxN (twoPow k) N
  have hm := omegaRayDyadicCutPotential_tail_one ρ k m (TreeN.le_maxN_left _ _)
  have hle := hN m (TreeN.le_maxN_right _ _)
  rw [hm, abs_of_zero_le (le_of_lt (zero_lt_one : (𝟘 : QStar) < 𝟙))] at hle
  have hlt : eps (K := QStar) (TreeN.succ TreeN.zero) < 𝟙 := by
    rw [← eps_zero]
    exact eps_succ_lt TreeN.zero
  exact TOField.not_lt_of_le hle hlt

theorem omegaRayTrace_smallEnergy_obstruction (ρ : OmegaForwardRay TreeN.zero) (k : TreeN) :
    ∃ V : OmegaNode TreeN.zero → QStar,
      OmegaExactPrimitiveEnergy TreeN.zero V (eps (K := QStar) k) ∧
      (∀ n, TreeN.PathLE (twoPow k) n → V (omegaForwardVertex ρ n) = 𝟙) ∧
      ¬ OmegaVanishesAlong V (fun n => omegaForwardVertex ρ n) := by
  exact ⟨omegaRayDyadicCutPotential ρ k, omegaRayDyadicCutPotential_exact_energy ρ k,
    omegaRayDyadicCutPotential_tail_one ρ k, omegaRayDyadicCutPotential_not_vanishes ρ k⟩

end Rootless
end LocalStar
