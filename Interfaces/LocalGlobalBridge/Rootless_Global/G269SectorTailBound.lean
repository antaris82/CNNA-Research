import Rootless_Global.G267SectorCutEnergy
import Rootless_Global.G258TailApproximationObstruction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSectorInteriorCost (U : OmegaNode TreeN.zero → QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) : QStar :=
  if memB e A then omegaEdgeCost TreeN.zero U e else 𝟘

theorem omegaSectorExterior_add_inside (U : OmegaNode TreeN.zero → QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    omegaPrimitiveExteriorCost U A e + omegaSectorInteriorCost U A e =
      omegaEdgeCost TreeN.zero U e := by
  unfold omegaPrimitiveExteriorCost omegaSectorInteriorCost
  cases h : memB e A with
  | false => simp only [Bool.false_eq_true, ite_false, add_zero]
  | true => simp only [ite_true, zero_add]

theorem omegaSectorInterior_sum (U : OmegaNode TreeN.zero → QStar)
    (A B : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A) (hB : NodupL B)
    (hAB : ∀ e, InL e A → InL e B) :
    sumL B (omegaSectorInteriorCost U A) = omegaEnergyOn TreeN.zero U A := by
  have he : sumL A (omegaSectorInteriorCost U A) = sumL B (omegaSectorInteriorCost U A) := by
    apply sumL_sub_carrier hA hB hAB
    intro e _ hn
    unfold omegaSectorInteriorCost
    rw [ite_eq_right (by intro hm; exact hn ((memB_iff e A).mp hm))]
  rw [← he]
  unfold omegaEnergyOn
  apply sumL_congr
  intro e heA
  unfold omegaSectorInteriorCost
  rw [ite_eq_left ((memB_iff e A).mpr heA)]

theorem omegaSectorExterior_sum (U : OmegaNode TreeN.zero → QStar)
    (A B : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A) (hB : NodupL B)
    (hAB : ∀ e, InL e A → InL e B) :
    sumL B (omegaPrimitiveExteriorCost U A) =
      omegaEnergyOn TreeN.zero U B + -omegaEnergyOn TreeN.zero U A := by
  have hsum : sumL B (omegaPrimitiveExteriorCost U A) + omegaEnergyOn TreeN.zero U A =
      omegaEnergyOn TreeN.zero U B := by
    rw [← omegaSectorInterior_sum U A B hA hB hAB, ← sumL_add]
    unfold omegaEnergyOn
    exact sumL_congr (fun e _ => omegaSectorExterior_add_inside U A e)
  calc
    sumL B (omegaPrimitiveExteriorCost U A) =
        (sumL B (omegaPrimitiveExteriorCost U A) + omegaEnergyOn TreeN.zero U A) +
          -omegaEnergyOn TreeN.zero U A := (CRing.add_sub_cancel_right _ _).symm
    _ = omegaEnergyOn TreeN.zero U B + -omegaEnergyOn TreeN.zero U A := by rw [hsum]

theorem omegaMatchedSide_exterior_bound (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    OmegaPrimitiveExteriorBound (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)
      (omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude +
        -omegaEnergyOn TreeN.zero (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)) := by
  letI : DecidableEq QStar := fun x y => LocalStar.decEqK x y
  intro F hF
  let U := omegaMatchedSidePotential (TreeN.succ b) z label amplitude
  let root := OmegaNode.side z label hl []
  let cuts := omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b))
  obtain ⟨m, hm⟩ := omegaMatchedSide_finite_sample_covered (TreeN.succ b) z label hl amplitude F
  let N := n + m
  have hn : TreeN.PathLE n N := TreeN.le_add n m
  have hmN : TreeN.PathLE m N := by
    change TreeN.PathLE m (n + m)
    rw [CSR.add_comm]
    exact TreeN.le_add m n
  have hAB : ∀ e, InL e (cuts n) → InL e (cuts N) :=
    omegaSectorEdgeCut_nested _ _ _ _ _ hn
  have hle : sumL F (omegaPrimitiveExteriorCost U (cuts n)) ≤
      sumL (cuts N) (omegaPrimitiveExteriorCost U (cuts n)) := by
    apply sectorSum_le_cover F (cuts N) _ hF (omegaSectorEdgeCut_nodup _ _ _ _)
    · intro e
      unfold omegaPrimitiveExteriorCost
      cases he : memB e (cuts n) with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        unfold omegaEdgeCost
        exact mul_self_nonneg _
      | true =>
        simp only [ite_true]
        exact TOField.le_refl _
    · intro e heF heN
      have hz : omegaEdgeDrop TreeN.zero U e = 𝟘 := by
        by_cases hz : omegaEdgeDrop TreeN.zero U e = 𝟘
        · exact hz
        · exact (heN (omegaSectorEdgeCut_nested _ _ _ _ _ hmN e (hm e heF hz))).elim
      unfold omegaPrimitiveExteriorCost
      cases he : memB e (cuts n) with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        unfold omegaEdgeCost
        rw [hz, zero_mul]
      | true => simp only [ite_true]
  have hex := omegaSectorExterior_sum U (cuts n) (cuts N)
    (omegaSectorEdgeCut_nodup _ _ _ _) (omegaSectorEdgeCut_nodup _ _ _ _) hAB
  rw [hex] at hle
  have htotal := omegaMatchedSide_cut_le_total b z label hl amplitude N
  exact TOField.le_trans hle (TOField.add_le_add_right _ htotal)


theorem omegaMatchedSide_exterior_geometric_bound (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    OmegaPrimitiveExteriorBound (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)
      ((omegaNoteArity (TreeN.succ b) * omegaMatchedSideShellEnergy
        (TreeN.succ b) z label hl amplitude TreeN.zero) *
        (omegaNoteDecay (TreeN.succ b) n *
          omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ b))))) := by
  have h := omegaMatchedSide_exterior_bound b z label hl amplitude n
  rw [omegaMatchedSide_cut_exact_residual] at h
  exact h

theorem omegaMatchedSide_truncation_error_bound (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN)
    (anchor : OmegaNode TreeN.zero) :
    omegaEnergyBound TreeN.zero
      (fun v => omegaMatchedSidePotential (TreeN.succ b) z label amplitude v +
        -omegaFiniteCutTruncation anchor
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)
          (omegaMatchedSidePotential (TreeN.succ b) z label amplitude) v)
      ((omegaNoteArity (TreeN.succ b) * omegaMatchedSideShellEnergy
        (TreeN.succ b) z label hl amplitude TreeN.zero) *
        (omegaNoteDecay (TreeN.succ b) n *
          omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ b))))) := by
  apply omegaCutError_energyBound_of_tail anchor _ (omegaSectorEdgeCut_nodup _ _ _ _) _
  exact omegaMatchedSide_exterior_geometric_bound b z label hl amplitude n


theorem omegaNoteBranching_inverse_le_half (b : TreeN) :
    inv (omegaNoteArity (TreeN.succ b)) ≤ eps (K := QStar) TreeN.one := by
  have hpaths : TreeN.PathLE (twoPow TreeN.one) (TreeN.succ (TreeN.succ b)) := by
    change TreeN.PathLE (TreeN.succ (TreeN.succ TreeN.zero)) (TreeN.succ (TreeN.succ b))
    exact TreeN.PathLE.succ_le UnitChild.only UnitChild.only
      (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.zero_le b))
  have h := TOField.inv_le_inv (TOField.natCast_twoPow_pos (K := QStar) TreeN.one)
    (TOField.natCast_le (K := QStar) hpaths)
  exact h

theorem omegaNoteBranching_decay_le_eps (b n : TreeN) :
    omegaNoteDecay (TreeN.succ b) n ≤ eps (K := QStar) n := by
  induction n with
  | nil =>
      change (𝟙 : QStar) ≤ eps TreeN.zero
      rw [TOField.eps_zero]
      exact TOField.le_refl _
  | cons c n ih =>
      cases c
      change omegaNoteDecay (TreeN.succ b) (TreeN.succ n) ≤ eps (TreeN.succ n)
      rw [omegaNoteDecay_succ]
      change inv (omegaNoteArity (TreeN.succ b)) * omegaNoteDecay (TreeN.succ b) n ≤ eps (TreeN.succ n)
      have heps : eps (K := QStar) (TreeN.succ n) = eps TreeN.one * eps n := by
        exact TOField.eps_add TreeN.one n
      rw [heps]
      exact TOField.mul_le_mul
        (TOField.le_of_lt (TOField.inv_pos (omegaNoteArity_positive _)))
        (omegaNoteBranching_inverse_le_half b)
        (omegaNoteDecay_nonneg _ _) ih

theorem omegaMatchedSideShellTotal_nonneg (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) :
    𝟘 ≤ omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude := by
  unfold omegaMatchedSideShellTotal
  exact TOField.mul_nonneg
    (TOField.mul_nonneg (TOField.le_of_lt (omegaNoteArity_positive _))
      (omegaMatchedSide_shell_zero_nonneg _ _ _ _ _))
    (omegaNoteBranching_fixedPoint_nonneg b)

def omegaMatchedSideTailModulus (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (k : TreeN) : TreeN :=
  k + TOField.archBound (omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude)

theorem omegaMatchedSide_geometric_le_eps (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (k : TreeN) :
    (omegaNoteArity (TreeN.succ b) * omegaMatchedSideShellEnergy
      (TreeN.succ b) z label hl amplitude TreeN.zero) *
      (omegaNoteDecay (TreeN.succ b) (omegaMatchedSideTailModulus b z label hl amplitude k) *
        omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ b)))) ≤ eps (K := QStar) k := by
  let C := omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude
  let j := TOField.archBound C
  have hC : 𝟘 ≤ C := omegaMatchedSideShellTotal_nonneg b z label hl amplitude
  have hbound : C ≤ natCast (K := QStar) (twoPow j) :=
    TOField.le_trans (TOField.le_archBound C) (TOField.natCast_le (TreeN.le_of_lt (lt_twoPow j)))
  have hdecay := omegaNoteBranching_decay_le_eps b (k + j)
  have hmul : C * omegaNoteDecay (TreeN.succ b) (k + j) ≤
      natCast (K := QStar) (twoPow j) * eps (K := QStar) (k + j) :=
    TOField.mul_le_mul hC hbound (omegaNoteDecay_nonneg _ _) hdecay
  rw [TOField.natCast_twoPow_mul_eps_add] at hmul
  change C * omegaNoteDecay (TreeN.succ b) (k + j) ≤ eps (K := QStar) k at hmul
  change (omegaNoteArity (TreeN.succ b) * omegaMatchedSideShellEnergy
      (TreeN.succ b) z label hl amplitude TreeN.zero) *
      (omegaNoteDecay (TreeN.succ b) (k + j) *
        omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ b)))) ≤ eps (K := QStar) k
  change ((omegaNoteArity (TreeN.succ b) * omegaMatchedSideShellEnergy
      (TreeN.succ b) z label hl amplitude TreeN.zero) *
        omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ b)))) *
        omegaNoteDecay (TreeN.succ b) (k + j) ≤ eps (K := QStar) k at hmul
  rw [mul_right_comm, mul_assoc] at hmul
  exact hmul


theorem omegaMatchedSide_tail_modulus (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) :
    OmegaPrimitiveCutTailMod (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)))
      (omegaMatchedSideTailModulus b z label hl amplitude) := by
  intro k F hF
  exact TOField.le_trans
    (omegaMatchedSide_exterior_geometric_bound b z label hl amplitude
      (omegaMatchedSideTailModulus b z label hl amplitude k) F hF)
    (omegaMatchedSide_geometric_le_eps b z label hl amplitude k)

theorem omegaMatchedSide_strong_free_response_approximation
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (anchor : OmegaNode TreeN.zero) (k n : TreeN)
    (hn : TreeN.PathLE (omegaMatchedSideTailModulus b z label hl amplitude k) n) :
    ∃ vs E, InL anchor vs ∧
      OmegaFiniteFreeResponse vs
        (omegaFiniteCutTruncation anchor
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)
          (omegaMatchedSidePotential (TreeN.succ b) z label amplitude))
        (omegaFiniteCutTruncation anchor
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)
          (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)) E ∧
      omegaEnergyBound TreeN.zero
        (fun v => omegaMatchedSidePotential (TreeN.succ b) z label amplitude v +
          -omegaFiniteCutTruncation anchor
            (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)
            (omegaMatchedSidePotential (TreeN.succ b) z label amplitude) v)
        (eps (K := QStar) k) := by
  apply omegaCutTailMod_freeResponse_strong_approximation anchor _ _
    (omegaSectorEdgeCut_nodup _ _ _) (omegaSectorEdgeCut_nested _ _ _)
    (omegaMatchedSideTailModulus b z label hl amplitude)
    (omegaMatchedSide_tail_modulus b z label hl amplitude) k n hn

end Rootless
end LocalStar
