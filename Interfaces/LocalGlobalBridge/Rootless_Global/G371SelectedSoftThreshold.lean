import Rootless_Global.G366SelectedVariationCompletion
import Rootless_Global.G208PrimitiveCutTailDensity
import Rootless_Global.G15FiniteVariance
import LocalStar.ScalarStrength

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaRationalClip (δ x : QStar) : QStar := Scalar.clampQ (-δ) δ x

theorem omegaClipInterval (δ : QStar) (hδ : 𝟘 ≤ δ) : -δ ≤ δ := by
  have hh := neg_le_neg hδ
  rw [neg_zero] at hh
  exact le_trans hh hδ

theorem omegaRationalClip_eq (δ x : QStar) (hl : -δ ≤ x) (hu : x ≤ δ) :
    omegaRationalClip δ x = x := by
  unfold omegaRationalClip
  cases le_or_lt x (-δ) with
  | inl h => rw [Scalar.clampQ_of_le h, le_antisymm hl h]
  | inr h =>
    cases le_or_lt δ x with
    | inl h' => rw [Scalar.clampQ_of_ge h h', le_antisymm h' hu]
    | inr h' => exact Scalar.clampQ_of_mid h h'

theorem omegaRationalClip_bounds (δ x : QStar) (hδ : 𝟘 ≤ δ) :
    -δ ≤ omegaRationalClip δ x ∧ omegaRationalClip δ x ≤ δ :=
  ⟨Scalar.clampQ_ge (omegaClipInterval δ hδ) x, Scalar.clampQ_le (omegaClipInterval δ hδ) x⟩

theorem omegaRationalClip_lipschitz (δ x y : QStar) (hδ : 𝟘 ≤ δ) :
    abs (omegaRationalClip δ x + -omegaRationalClip δ y) ≤ abs (x + -y) :=
  Scalar.abs_clampQ_sub (omegaClipInterval δ hδ) x y

theorem omegaRationalClip_difference_bound (δ x y : QStar) (hδ : 𝟘 ≤ δ) :
    abs (omegaRationalClip δ x + -omegaRationalClip δ y) ≤ δ + δ := by
  have hx := omegaRationalClip_bounds δ x hδ
  have hy := omegaRationalClip_bounds δ y hδ
  have h1 := neg_le_neg hy.1
  have h2 := neg_le_neg hy.2
  rw [neg_neg] at h1
  apply abs_le_of
  · rw [neg_add]
    exact add_le_add hx.1 h2
  · exact add_le_add hx.2 h1

theorem omegaRationalSquare_le_of_abs_le (x y : QStar) (h : abs x ≤ abs y) :
    x * x ≤ y * y := by
  have hh := mul_le_mul (abs_nonneg x) h (abs_nonneg x) h
  rw [← abs_mul x x, ← abs_mul y y,
    abs_of_zero_le (mul_self_nonneg x), abs_of_zero_le (mul_self_nonneg y)] at hh
  exact hh

def omegaSoftThreshold (δ x : QStar) : QStar := x + -omegaRationalClip δ x

theorem omegaSoftThreshold_zero (δ x : QStar) (h : abs x ≤ δ) : omegaSoftThreshold δ x = 𝟘 := by
  unfold omegaSoftThreshold
  rw [omegaRationalClip_eq δ x (neg_le_of_abs_le h) (le_of_abs_le h), add_neg_cancel]

theorem omegaSoftThreshold_residual (δ x : QStar) : x + -omegaSoftThreshold δ x = omegaRationalClip δ x := by
  unfold omegaSoftThreshold
  rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

theorem omegaSoftThreshold_selected (root : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (U : OmegaNode TreeN.zero → QStar) (δ : QStar) (hδ : 𝟘 ≤ δ)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaSelectedSideConstant root cs U)
    (S : List (OmegaNode TreeN.zero)) (hS : ∀ v, InL v S → OmegaSelectedDescendant root cs v)
    (hsmall : ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → abs (U v) ≤ δ) :
    OmegaFiniteSelectedVariation root cs (fun v => omegaSoftThreshold δ (U v)) := by
  apply (omegaFiniteCoMoving_intrinsic_iff root cs hcs _).mpr
  refine ⟨?_, ?_, S, hS, ?_⟩
  · intro x hx
    change omegaSoftThreshold δ (U x) = 𝟘
    rw [hout x hx]
    exact omegaSoftThreshold_zero δ 𝟘 (by rw [abs_zero]; exact hδ)
  · intro v hv c hc x hx
    change omegaSoftThreshold δ (U x) = omegaSoftThreshold δ (U v)
    rw [hside v hv c hc x hx]
  · intro x hx hnx
    exact omegaSoftThreshold_zero δ (U x) (hsmall x hx hnx)

theorem omegaSoftThreshold_error_edge_le (U : OmegaNode TreeN.zero → QStar) (δ : QStar) (hδ : 𝟘 ≤ δ)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeCost TreeN.zero (fun v => U v + -omegaSoftThreshold δ (U v)) e ≤
      omegaEdgeCost TreeN.zero U e := by
  unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
  dsimp only
  rw [omegaSoftThreshold_residual δ (U e.1),
    omegaSoftThreshold_residual δ (U (omegaStep TreeN.zero e.1 e.2))]
  exact omegaRationalSquare_le_of_abs_le _ _ (omegaRationalClip_lipschitz δ _ _ hδ)

theorem omegaSoftThreshold_error_edge_small (U : OmegaNode TreeN.zero → QStar) (δ : QStar) (hδ : 𝟘 ≤ δ)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeCost TreeN.zero (fun v => U v + -omegaSoftThreshold δ (U v)) e ≤ (δ + δ) * (δ + δ) := by
  unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
  dsimp only
  rw [omegaSoftThreshold_residual δ (U e.1),
    omegaSoftThreshold_residual δ (U (omegaStep TreeN.zero e.1 e.2))]
  apply omegaRationalSquare_le_of_abs_le
  have hh := add_le_add hδ hδ
  rw [add_zero] at hh
  rw [abs_of_zero_le hh]
  exact omegaRationalClip_difference_bound δ _ _ hδ

theorem omegaSoftThreshold_probe_count (A F : List (OmegaOrientedEdge TreeN.zero))
    (hA : NodupL A) (hF : NodupL F) (t : QStar) (ht : 𝟘 ≤ t) :
    sumL F (fun e => ind (memB e A) * t) ≤ natCast (countL A) * t := by
  have he : sumL F (fun e => ind (memB e A) * t) =
      sumL F (fun e => sumL A (fun a => pt e a * t)) := by
    apply sumL_congr
    intro e _
    exact (sumL_pt hA e (fun _ => t)).symm
  rw [he, sumL_swap, ← omegaFiniteSumConstant]
  apply sumL_le
  intro a _
  rw [sumL_congr (g := fun e => pt a e * t) (fun e _ => by rw [pt_comm]), sumL_pt hF]
  cases hb : memB a F with
  | true => rw [ind_true, one_mul]; exact le_refl _
  | false => rw [ind_false, zero_mul]; exact ht

theorem omegaSoftThreshold_error_bound (U : OmegaNode TreeN.zero → QStar)
    (δ : QStar) (hδ : 𝟘 ≤ δ) (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (r : QStar) (htail : OmegaPrimitiveExteriorBound U A r) :
    omegaEnergyBound TreeN.zero (fun v => U v + -omegaSoftThreshold δ (U v))
      (natCast (countL A) * ((δ + δ) * (δ + δ)) + r) := by
  intro F hF
  let t := (δ + δ) * (δ + δ)
  have h : omegaEnergyOn TreeN.zero (fun v => U v + -omegaSoftThreshold δ (U v)) F ≤
      sumL F (fun e => ind (memB e A) * t + omegaPrimitiveExteriorCost U A e) := by
    apply sumL_le
    intro e _
    unfold omegaPrimitiveExteriorCost
    cases he : memB e A with
    | true =>
      rw [ind_true, one_mul]
      change _ ≤ t + 𝟘
      rw [add_zero]
      exact omegaSoftThreshold_error_edge_small U δ hδ e
    | false =>
      rw [ind_false, zero_mul]
      change _ ≤ 𝟘 + omegaEdgeCost TreeN.zero U e
      rw [zero_add]
      exact omegaSoftThreshold_error_edge_le U δ hδ e
  rw [sumL_add] at h
  exact le_trans h (add_le_add (omegaSoftThreshold_probe_count A F hA hF t (mul_self_nonneg _)) (htail F hF))

theorem omegaSoftThreshold_precision (A : List (OmegaOrientedEdge TreeN.zero)) (k : TreeN) :
    ∃ j : TreeN, natCast (countL A) * ((eps (K := QStar) j + eps j) * (eps j + eps j)) ≤
      eps (TreeN.succ k) := by
  let N : QStar := natCast (countL A)
  let d := eps (K := QStar) (TreeN.succ k)
  have hN : 𝟘 ≤ N := natCast_nonneg _
  have hNp : 𝟘 < N + 𝟙 := TOField.lt_of_lt_of_le zero_lt_one (by
    have hh := add_le_add_right (𝟙 : QStar) hN
    rw [zero_add] at hh
    exact hh)
  have hd : 𝟘 < d := eps_pos _
  obtain ⟨i, hi⟩ := exists_eps_lt (mul_pos hd (inv_pos hNp))
  refine ⟨TreeN.succ i, ?_⟩
  change N * ((eps (K := QStar) (TreeN.succ i) + eps (TreeN.succ i)) *
    (eps (TreeN.succ i) + eps (TreeN.succ i))) ≤ d
  rw [eps_succ_add]
  have hs : eps (K := QStar) i * eps i ≤ eps i := by
    have hh := mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) i) (eps_le_one (K := QStar) i)
    rw [mul_one] at hh
    exact hh
  have hx := mul_le_mul_of_nonneg_left (le_of_lt hNp) (le_of_lt hi)
  rw [mul_left_comm, mul_inv_self (ne_zero_of_pos hNp), mul_one] at hx
  exact le_trans (mul_le_mul_of_nonneg_left hN hs)
    (le_trans (mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) i) (le_add_of_nonneg_right zero_le_one)) hx)

theorem omegaFiniteSelectedVariation_rational_dense (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : OmegaNode TreeN.zero → QStar)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaSelectedSideConstant root cs U)
    (hvanish : ∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
      (∀ v, InL v S → OmegaSelectedDescendant root cs v) ∧
      ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → abs (U v) ≤ eps k)
    (htail : ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero),
      NodupL A ∧ OmegaPrimitiveExteriorBound U A (eps k)) (k : TreeN) :
    ∃ V : OmegaNode TreeN.zero → QStar, OmegaFiniteSelectedVariation root cs V ∧
      omegaEnergyBound TreeN.zero (fun v => U v + -V v) (eps k) := by
  obtain ⟨A, hA, hrest⟩ := htail (TreeN.succ k)
  obtain ⟨j, hj⟩ := omegaSoftThreshold_precision A k
  obtain ⟨S, hS, hsmall⟩ := hvanish j
  let δ := eps (K := QStar) j
  refine ⟨fun v => omegaSoftThreshold δ (U v),
    omegaSoftThreshold_selected root cs hcs U δ (eps_nonneg j) hout hside S hS hsmall, ?_⟩
  have h := omegaSoftThreshold_error_bound U δ (eps_nonneg j) A hA (eps (TreeN.succ k)) hrest
  intro F hF
  have hh := add_le_add_right (eps (K := QStar) (TreeN.succ k)) hj
  rw [eps_succ_add] at hh
  exact le_trans (h F hF) hh

end Rootless
end LocalStar
