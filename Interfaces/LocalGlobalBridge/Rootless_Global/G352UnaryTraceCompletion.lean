import Rootless_Global.G347SelectedTraceCutObstruction
import Rootless_Global.G348SelectedFiniteInterpolation

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaUnarySelectedRay (root : OmegaNode TreeN.zero) (c : TreeN) :
    OmegaForwardRay TreeN.zero := ⟨root, fun _ => c⟩

theorem omegaUnarySelectedRay_selected (root : OmegaNode TreeN.zero) (c : TreeN) :
    OmegaSelectedForwardRay root [c] (omegaUnarySelectedRay root c) := by
  exact ⟨rfl, fun _ => Or.inl rfl⟩

theorem omegaUnarySelectedDescendant_asRay (root : OmegaNode TreeN.zero) (c : TreeN)
    (x : OmegaNode TreeN.zero) (hx : OmegaSelectedDescendant root [c] x) :
    ∃ n, x = omegaForwardVertex (omegaUnarySelectedRay root c) n := by
  induction hx with
  | origin =>
    refine ⟨TreeN.zero, ?_⟩
    change root = omegaRayVertex TreeN.zero root (fun _ => c) TreeN.zero
    rw [omegaRayVertex_zero]
  | child hv d hd ih =>
    obtain ⟨n, hn⟩ := ih
    change d = c ∨ False at hd
    have he : d = c := hd.resolve_right (fun h => h)
    refine ⟨TreeN.succ n, ?_⟩
    rw [he, hn]
    change omegaStep TreeN.zero (omegaRayVertex TreeN.zero root (fun _ => c) n) c =
      omegaRayVertex TreeN.zero root (fun _ => c) (TreeN.succ n)
    rw [omegaRayVertex_succ]

theorem omegaChildPrefix_complete_lt (n k : TreeN) (h : TreeN.PathLT k n) :
    InL k (omegaChildPrefix n) := by
  induction n with
  | nil => exact (TreeN.not_lt_zero k h).elim
  | cons t n ih =>
    rw [UnaryPath.cons_eq_extend t n] at h ⊢
    have hk := TreeN.le_of_lt_succ h
    cases TreeN.lt_or_eq_or_gt k n with
    | inl hlt => exact Or.inr (ih hlt)
    | inr he =>
      cases he with
      | inl heq => exact Or.inl heq
      | inr hgt => exact (TreeN.not_lt_of_le hk hgt).elim

def omegaUnaryTraceApprox (root : OmegaNode TreeN.zero) (c k : TreeN) :
    OmegaNode TreeN.zero → QStar :=
  fun x => omegaRootConeIndicator root x +
    -omegaRayDyadicCutPotential (omegaUnarySelectedRay root c) k x

def omegaUnaryTraceCentres (root : OmegaNode TreeN.zero) (c k : TreeN) :
    List (OmegaNode TreeN.zero) :=
  mapL (omegaForwardVertex (omegaUnarySelectedRay root c))
    (omegaChildPrefix (twoPow k))

theorem omegaUnaryTraceCentres_selected (root : OmegaNode TreeN.zero) (c k : TreeN)
    (v : OmegaNode TreeN.zero) (hv : InL v (omegaUnaryTraceCentres root c k)) :
    OmegaSelectedDescendant root [c] v := by
  obtain ⟨n, _, hn⟩ := inL_mapL_inv hv
  rw [hn]
  exact omegaSelectedForwardRay_descendant root [c] (omegaUnarySelectedRay root c)
    (omegaUnarySelectedRay_selected root c) n

theorem omegaUnaryTraceApprox_selected_support (root : OmegaNode TreeN.zero) (c k : TreeN)
    (x : OmegaNode TreeN.zero) (hx : OmegaSelectedDescendant root [c] x)
    (hout : ¬ InL x (omegaUnaryTraceCentres root c k)) :
    omegaUnaryTraceApprox root c k x = 𝟘 := by
  obtain ⟨n, hn⟩ := omegaUnarySelectedDescendant_asRay root c x hx
  have hnlarge : TreeN.PathLE (twoPow k) n := by
    apply TreeN.le_of_not_lt
    intro hlt
    apply hout
    rw [hn]
    exact inL_mapL (omegaForwardVertex (omegaUnarySelectedRay root c))
      (omegaChildPrefix_complete_lt _ _ hlt)
  rw [hn]
  unfold omegaUnaryTraceApprox
  rw [omegaRootConeIndicator_selectedRay root [c] (omegaUnarySelectedRay root c)
      (omegaUnarySelectedRay_selected root c) n,
    omegaRayDyadicCutPotential_tail_one _ k n hnlarge, add_neg_cancel]

theorem omegaUnaryTraceApprox_outside (root : OmegaNode TreeN.zero) (c k : TreeN)
    (x : OmegaNode TreeN.zero) (hx : ¬ OmegaInCone TreeN.zero root x) :
    omegaUnaryTraceApprox root c k x = 𝟘 := by
  have hv : omegaRootConeIndicator root x = 𝟘 := by
    unfold omegaRootConeIndicator
    apply omegaPrimitiveCutPotential_outside
    rw [omegaStep_parent]
    exact hx
  have hd : omegaRayDyadicCutPotential (omegaUnarySelectedRay root c) k x = 𝟘 := by
    unfold omegaRayDyadicCutPotential omegaFiniteCutSum omegaRayDyadicCutCoefficients
    rw [sectorSumMap]
    have hs : sumL (omegaChildPrefix (twoPow k))
        (fun n => omegaPrimitiveCutPotential
          (omegaForwardVertex (omegaUnarySelectedRay root c) n) c 𝟘
          (eps (K := QStar) k) x) = 𝟘 := by
      apply sumL_eq_zero
      intro n _
      apply omegaPrimitiveCutPotential_outside
      intro hh
      apply hx
      have hi := omegaSelectedDescendant_inCone root [c] _
        (omegaSelectedForwardRay_descendant root [c] (omegaUnarySelectedRay root c)
          (omegaUnarySelectedRay_selected root c) n)
      exact omegaConfluentCone_trans root _ x
        (omega_inCone_step TreeN.zero root _ c hi) hh
    change (𝟘 : QStar) + sumL (omegaChildPrefix (twoPow k))
      (fun n => omegaPrimitiveCutPotential
        (omegaForwardVertex (omegaUnarySelectedRay root c) n) c 𝟘
        (eps (K := QStar) k) x) = 𝟘
    rw [hs, zero_add]
  unfold omegaUnaryTraceApprox
  rw [hv, hd, neg_zero, zero_add]

theorem omegaUnarySideEdge_ne_selected (root : OmegaNode TreeN.zero) (c : TreeN)
    (v : OmegaNode TreeN.zero) (hv : OmegaSelectedDescendant root [c] v)
    (side : TreeN) (hside : ¬ InL side [c]) (u : OmegaNode TreeN.zero) (d : TreeN)
    (hu : (u = v ∧ d = side) ∨ OmegaInCone TreeN.zero (omegaStep TreeN.zero v side) u)
    (s : OmegaNode TreeN.zero) (hs : OmegaSelectedDescendant root [c] s) :
    (u, d) ≠ (s, c) := by
  intro he
  have huEq := congrArg Prod.fst he
  have hdEq := congrArg Prod.snd he
  change u = s at huEq
  change d = c at hdEq
  cases hu with
  | inl h =>
    apply hside
    have hh : side = c := h.2.symm.trans hdEq
    exact Or.inl hh
  | inr h =>
    apply omegaSelectedDescendant_not_sideCone root [c] v hv side hside s hs
    rw [← huEq]
    exact h

theorem omegaUnarySideEdge_ne_incoming (root : OmegaNode TreeN.zero) (c : TreeN)
    (v : OmegaNode TreeN.zero) (hv : OmegaSelectedDescendant root [c] v)
    (side : TreeN) (hside : ¬ InL side [c]) (u : OmegaNode TreeN.zero) (d : TreeN)
    (hu : (u = v ∧ d = side) ∨ OmegaInCone TreeN.zero (omegaStep TreeN.zero v side) u) :
    (u, d) ≠ (omegaParent TreeN.zero root, omegaIncoming TreeN.zero root) := by
  intro he
  have hp := congrArg Prod.fst he
  have hi := congrArg Prod.snd he
  change u = omegaParent TreeN.zero root at hp
  change d = omegaIncoming TreeN.zero root at hi
  have hnot := omegaSelectedDescendant_not_sideCone root [c] v hv side hside root
    OmegaSelectedDescendant.origin
  apply hnot
  cases hu with
  | inl h =>
    obtain ⟨rfl, rfl⟩ := h
    rw [hp, hi, omegaStep_parent]
    exact ⟨[], rfl⟩
  | inr h =>
    have hh := omega_inCone_step TreeN.zero _ u d h
    rw [hp, hi, omegaStep_parent] at hh
    exact hh

theorem omegaUnary_sideConstant_of_drops (root : OmegaNode TreeN.zero) (c : TreeN)
    (U : OmegaNode TreeN.zero → QStar)
    (h : ∀ v, OmegaSelectedDescendant root [c] v → ∀ side, ¬ InL side [c] →
      ∀ u d, ((u = v ∧ d = side) ∨ OmegaInCone TreeN.zero (omegaStep TreeN.zero v side) u) →
      omegaEdgeDrop TreeN.zero U (u, d) = 𝟘) :
    OmegaSelectedSideConstant root [c] U := by
  intro v hv side hside x hx
  have hfirst := h v hv side hside v side (Or.inl ⟨rfl, rfl⟩)
  change U v + -U (omegaStep TreeN.zero v side) = 𝟘 at hfirst
  have heq := (LocalStar.sub_eq_zero_iff _ _).mp hfirst
  obtain ⟨path, hp⟩ := hx
  rw [← hp]
  clear hp
  have hwalk : ∀ path : Word TreeN,
      U (omegaDescend TreeN.zero (omegaStep TreeN.zero v side) path) =
        U (omegaStep TreeN.zero v side) := by
    intro path
    induction path with
    | nil => rfl
    | cons d ds ih =>
      change U (omegaStep TreeN.zero
        (omegaDescend TreeN.zero (omegaStep TreeN.zero v side) ds) d) = _
      have hh := h v hv side hside _ d (Or.inr ⟨ds, rfl⟩)
      change U (omegaDescend TreeN.zero (omegaStep TreeN.zero v side) ds) +
        -U (omegaStep TreeN.zero
          (omegaDescend TreeN.zero (omegaStep TreeN.zero v side) ds) d) = 𝟘 at hh
      exact ((LocalStar.sub_eq_zero_iff _ _).mp hh).symm.trans ih
  exact (hwalk path).trans heq.symm

theorem omegaUnaryTraceApprox_sideConstant (root : OmegaNode TreeN.zero) (c k : TreeN) :
    OmegaSelectedSideConstant root [c] (omegaUnaryTraceApprox root c k) := by
  have hV : OmegaSelectedSideConstant root [c] (omegaRootConeIndicator root) := by
    apply omegaUnary_sideConstant_of_drops
    intro v hv side hside u d hu
    exact omegaPrimitiveCutPotential_noExterior _ _ 𝟘 𝟙 (u, d)
      (omegaUnarySideEdge_ne_incoming root c v hv side hside u d hu)
  have hD : OmegaSelectedSideConstant root [c]
      (omegaRayDyadicCutPotential (omegaUnarySelectedRay root c) k) := by
    apply omegaUnary_sideConstant_of_drops
    intro v hv side hside u d hu
    apply omegaFiniteCutSum_noExterior
    intro hm
    rw [omegaRayDyadicCutCoefficients_edges] at hm
    obtain ⟨n, _, he⟩ := inL_mapL_inv hm
    have hs := omegaSelectedForwardRay_descendant root [c] (omegaUnarySelectedRay root c)
      (omegaUnarySelectedRay_selected root c) n
    apply omegaUnarySideEdge_ne_selected root c v hv side hside u d hu _ hs
    exact he
  intro v hv side hside x hx
  change omegaRootConeIndicator root x +
      -omegaRayDyadicCutPotential (omegaUnarySelectedRay root c) k x =
    omegaRootConeIndicator root v +
      -omegaRayDyadicCutPotential (omegaUnarySelectedRay root c) k v
  rw [hV v hv side hside x hx, hD v hv side hside x hx]

theorem omegaUnaryTraceApprox_finiteCoMoving (root : OmegaNode TreeN.zero) (c k : TreeN) :
    ∃ moves : List OmegaCoMovingMove,
      (∀ m, InL m moves → OmegaSelectedDescendant root [c] m.vertex ∧ m.children = [c]) ∧
      omegaUnaryTraceApprox root c k = omegaFiniteCoMovingPotential moves := by
  apply (omegaFiniteCoMoving_intrinsic_iff root [c] ⟨fun h => h, trivial⟩ _).mpr
  exact ⟨omegaUnaryTraceApprox_outside root c k,
    omegaUnaryTraceApprox_sideConstant root c k,
    omegaUnaryTraceCentres root c k, omegaUnaryTraceCentres_selected root c k,
    omegaUnaryTraceApprox_selected_support root c k⟩

theorem omegaUnary_energyOn_neg (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (fun x => -U x) F = omegaEnergyOn TreeN.zero U F := by
  unfold omegaEnergyOn
  apply sumL_congr
  intro e _
  have hd : omegaEdgeDrop TreeN.zero (fun x => -U x) e = -omegaEdgeDrop TreeN.zero U e := by
    unfold omegaEdgeDrop omegaOutFlux
    rw [neg_neg, LocalStar.neg_sub_eq, add_comm]
  unfold omegaEdgeCost
  rw [hd, neg_mul_neg]

theorem omegaUnaryTraceApprox_difference (root : OmegaNode TreeN.zero) (c k : TreeN) :
    (fun x => omegaUnaryTraceApprox root c k x + -omegaRootConeIndicator root x) =
      (fun x => -omegaRayDyadicCutPotential (omegaUnarySelectedRay root c) k x) := by
  funext x
  unfold omegaUnaryTraceApprox
  rw [add_comm (omegaRootConeIndicator root x), add_assoc, add_neg_cancel, add_zero]

theorem omegaUnaryTraceApprox_difference_exact_energy (root : OmegaNode TreeN.zero) (c k : TreeN) :
    OmegaExactPrimitiveEnergy TreeN.zero
      (fun x => omegaUnaryTraceApprox root c k x + -omegaRootConeIndicator root x)
      (eps (K := QStar) k) := by
  rw [omegaUnaryTraceApprox_difference]
  have he := omegaRayDyadicCutPotential_exact_energy (omegaUnarySelectedRay root c) k
  constructor
  · intro F hF
    rw [omegaUnary_energyOn_neg]
    exact he.1 F hF
  · intro M hM
    apply he.2 M
    intro F hF
    have h := hM F hF
    rw [omegaUnary_energyOn_neg] at h
    exact h

theorem omegaUnaryTraceApprox_vanishes (root : OmegaNode TreeN.zero) (c k : TreeN) :
    OmegaVanishesAlong (omegaUnaryTraceApprox root c k)
      (fun n => omegaForwardVertex (omegaUnarySelectedRay root c) n) := by
  obtain ⟨moves, hmoves, heq⟩ := omegaUnaryTraceApprox_finiteCoMoving root c k
  rw [heq]
  exact omegaFiniteCoMoving_selectedRay_vanishes root [c] ⟨fun h => h, trivial⟩
    moves hmoves (omegaUnarySelectedRay root c) (omegaUnarySelectedRay_selected root c)

theorem omegaUnaryTrace_energyClosure_obstruction (root : OmegaNode TreeN.zero) (c k : TreeN) :
    (∃ moves : List OmegaCoMovingMove,
      (∀ m, InL m moves → OmegaSelectedDescendant root [c] m.vertex ∧ m.children = [c]) ∧
      omegaUnaryTraceApprox root c k = omegaFiniteCoMovingPotential moves) ∧
    OmegaVanishesAlong (omegaUnaryTraceApprox root c k)
      (fun n => omegaForwardVertex (omegaUnarySelectedRay root c) n) ∧
    OmegaExactPrimitiveEnergy TreeN.zero
      (fun x => omegaUnaryTraceApprox root c k x + -omegaRootConeIndicator root x)
      (eps (K := QStar) k) ∧
    ¬ OmegaVanishesAlong (omegaRootConeIndicator root)
      (fun n => omegaForwardVertex (omegaUnarySelectedRay root c) n) := by
  exact ⟨omegaUnaryTraceApprox_finiteCoMoving root c k,
    omegaUnaryTraceApprox_vanishes root c k,
    omegaUnaryTraceApprox_difference_exact_energy root c k,
    omegaRootConeIndicator_not_selectedRayVanishes root [c]
      (omegaUnarySelectedRay root c) (omegaUnarySelectedRay_selected root c)⟩

end Rootless
end LocalStar
