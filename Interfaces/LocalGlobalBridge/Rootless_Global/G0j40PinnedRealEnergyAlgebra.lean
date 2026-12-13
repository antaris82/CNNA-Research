import Rootless_Global.G0j39PinnedRealEnergyCarrier
import Foundation.RealListSums

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaRealTwo : TreeR QStar := 𝟙 + 𝟙

theorem omegaRealTwo_nonneg : (𝟘 : TreeR QStar) ≤ omegaRealTwo := by
  have h : TreeR.ofQ (𝟘 : QStar) ≤ TreeR.ofQ omegaGeneralTwo :=
    TreeR.ofQ_le_ofQ omegaGeneralTwo_nonneg
  unfold omegaGeneralTwo at h
  rw [TreeR.ofQ_add, TreeR.ofQ_one] at h
  exact h

theorem omegaReal_square_nonneg (x : TreeR QStar) : (𝟘 : TreeR QStar) ≤ x * x := by
  induction x using TreeR.ind_mkR with
  | h c =>
      have hc := TreeR.ofQ_seq_converges c
      have hz : TreeR.ConvergesTo
          (fun _ => TreeR.ofQ (𝟘 : QStar)) (𝟘 : TreeR QStar) :=
        TreeR.ofQ_seq_converges (TOField.constSeq 𝟘)
      have hp := TreeR.converges_mul hc hc
      exact omegaConverges_le_of_pointwise
        (fun _ => TreeR.ofQ (𝟘 : QStar))
        (fun n => TreeR.ofQ (c.seq n) * TreeR.ofQ (c.seq n))
        𝟘 (TreeR.mkR c * TreeR.mkR c) hz hp (fun n => by
          have hq : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (c.seq n * c.seq n) :=
            TreeR.ofQ_le_ofQ (LocalStar.mul_self_nonneg (c.seq n))
          rw [TreeR.ofQ_mul] at hq
          exact hq)

theorem omegaReal_sq_sub_eq (p q : TreeR QStar) :
    (q + -p) * (q + -p) =
      q * q + p * p + -((𝟙 + 𝟙) * (p * q)) := by
  rw [add_mul_self, neg_mul_neg, mul_neg, mul_neg, mul_comm q p]
  exact add_right_comm _ _ _

theorem omegaReal_rearr6 (Q P T : TreeR QStar) :
    Q + P + -T + (Q + T + P) = Q + Q + (P + P) := by
  rw [add_right_comm Q T P, add_add_add_comm (Q + P) (-T) (Q + P) T,
    neg_add_cancel, add_zero, add_add_add_comm Q P Q P]

theorem omegaReal_edge_upper (p q : TreeR QStar) :
    (q + -p) * (q + -p) ≤
      (𝟙 + 𝟙) * (q * q) + (𝟙 + 𝟙) * (p * p) := by
  have h : (q + -p) * (q + -p) + (q + p) * (q + p) =
      (𝟙 + 𝟙) * (q * q) + (𝟙 + 𝟙) * (p * p) := by
    rw [omegaReal_sq_sub_eq, add_mul_self, mul_comm q p,
      two_mul' (q * q), two_mul' (p * p)]
    exact omegaReal_rearr6 _ _ _
  rw [← h]
  have h2 := TreeR.add_le_add_left
    ((q + -p) * (q + -p)) (omegaReal_square_nonneg (q + p))
  rw [add_zero] at h2
  exact h2

theorem omegaReal_square_triangle (a b : TreeR QStar) :
    (a + b) * (a + b) ≤
      omegaRealTwo * (a * a) + omegaRealTwo * (b * b) := by
  have h := omegaReal_edge_upper (-b) a
  rw [neg_neg, neg_mul_neg] at h
  exact h

theorem omegaRealEdgeDrop_add
    (A B : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (fun v => A v + B v) e =
      omegaRealEdgeDrop A e + omegaRealEdgeDrop B e := by
  change (A e.1 + B e.1) +
      -(A (omegaStep TreeN.zero e.1 e.2) + B (omegaStep TreeN.zero e.1 e.2)) =
      (A e.1 + -A (omegaStep TreeN.zero e.1 e.2)) +
        (B e.1 + -B (omegaStep TreeN.zero e.1 e.2))
  exact (LocalStar.sub_add_sub_comm _ _ _ _).symm

theorem omegaRealEnergyOn_triangle
    (A B : OmegaNode TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (fun v => A v + B v) F ≤
      omegaRealTwo * omegaRealEnergyOn A F +
        omegaRealTwo * omegaRealEnergyOn B F := by
  have hStep :
      SComplex.sumRL F (omegaRealEdgeCost (fun v => A v + B v)) ≤
      SComplex.sumRL F (fun e =>
        omegaRealTwo * omegaRealEdgeCost A e +
          omegaRealTwo * omegaRealEdgeCost B e) := by
    apply SComplex.sumRL_le
    intro e _
    change omegaRealEdgeDrop (fun v => A v + B v) e *
        omegaRealEdgeDrop (fun v => A v + B v) e ≤
        omegaRealTwo * (omegaRealEdgeDrop A e * omegaRealEdgeDrop A e) +
        omegaRealTwo * (omegaRealEdgeDrop B e * omegaRealEdgeDrop B e)
    rw [omegaRealEdgeDrop_add]
    exact omegaReal_square_triangle _ _
  have hSum :
      SComplex.sumRL F (fun e =>
        omegaRealTwo * omegaRealEdgeCost A e +
          omegaRealTwo * omegaRealEdgeCost B e) =
      omegaRealTwo * SComplex.sumRL F (omegaRealEdgeCost A) +
        omegaRealTwo * SComplex.sumRL F (omegaRealEdgeCost B) := by
    rw [SComplex.sumRL_add, SComplex.sumRL_mul_left, SComplex.sumRL_mul_left]
  unfold omegaRealEnergyOn
  rw [hSum] at hStep
  exact hStep

theorem omegaRealEnergyOn_nonneg
    (A : OmegaNode TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    (𝟘 : TreeR QStar) ≤ omegaRealEnergyOn A F := by
  unfold omegaRealEnergyOn
  apply SComplex.sumRL_nonneg
  intro e _
  unfold omegaRealEdgeCost
  exact omegaReal_square_nonneg (omegaRealEdgeDrop A e)

theorem omegaRealBoundedEnergy_add
    (A B : OmegaNode TreeN.zero → TreeR QStar)
    (hA : OmegaRealBoundedEnergy A)
    (hB : OmegaRealBoundedEnergy B) :
    OmegaRealBoundedEnergy (fun v => A v + B v) := by
  obtain ⟨M, hM⟩ := hA
  obtain ⟨N, hN⟩ := hB
  refine ⟨omegaRealTwo * M + omegaRealTwo * N, ?_⟩
  intro F hF
  have hTriangle := omegaRealEnergyOn_triangle A B F
  have hUpper :
      omegaRealTwo * omegaRealEnergyOn A F +
        omegaRealTwo * omegaRealEnergyOn B F ≤
      omegaRealTwo * M + omegaRealTwo * N :=
    TreeR.add_le_add
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hM F hF))
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hN F hF))
  exact TreeR.le_trans hTriangle hUpper

theorem omegaRealEdgeDrop_neg
    (A : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (fun v => -A v) e = -omegaRealEdgeDrop A e := by
  change -A e.1 + -(-A (omegaStep TreeN.zero e.1 e.2)) =
    -(A e.1 + -A (omegaStep TreeN.zero e.1 e.2))
  rw [neg_add]

theorem omegaRealEnergyOn_neg
    (A : OmegaNode TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (fun v => -A v) F = omegaRealEnergyOn A F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaRealEdgeCost (fun v => -A v) e +
        omegaRealEnergyOn (fun v => -A v) es =
        omegaRealEdgeCost A e + omegaRealEnergyOn A es
      unfold omegaRealEdgeCost
      rw [omegaRealEdgeDrop_neg, neg_mul_neg, ih]

theorem omegaRealBoundedEnergy_neg
    (A : OmegaNode TreeN.zero → TreeR QStar)
    (hA : OmegaRealBoundedEnergy A) :
    OmegaRealBoundedEnergy (fun v => -A v) := by
  obtain ⟨M, hM⟩ := hA
  exact ⟨M, fun F hF => by
    rw [omegaRealEnergyOn_neg]
    exact hM F hF⟩

theorem omegaRealBoundedEnergy_zero :
    OmegaRealBoundedEnergy (fun _ : OmegaNode TreeN.zero => (𝟘 : TreeR QStar)) := by
  refine ⟨𝟘, ?_⟩
  intro F _
  have hZero : omegaRealEnergyOn
      (fun _ : OmegaNode TreeN.zero => (𝟘 : TreeR QStar)) F = 𝟘 := by
    unfold omegaRealEnergyOn
    apply SComplex.sumRL_eq_zero F
    intro e _
    unfold omegaRealEdgeCost omegaRealEdgeDrop
    rw [neg_zero, zero_add, zero_mul]
  rw [hZero]
  exact TreeR.le_refl _

def omegaPinnedRealZero (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealEnergyCarrier anchor where
  potential := fun _ => 𝟘
  gauge := rfl
  finiteEnergy := omegaRealBoundedEnergy_zero

def omegaPinnedRealAdd
    {anchor : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier anchor) :
    OmegaPinnedRealEnergyCarrier anchor where
  potential := fun v => A.potential v + B.potential v
  gauge := by rw [A.gauge, B.gauge, add_zero]
  finiteEnergy := omegaRealBoundedEnergy_add _ _ A.finiteEnergy B.finiteEnergy

def omegaPinnedRealNeg
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    OmegaPinnedRealEnergyCarrier anchor where
  potential := fun v => -A.potential v
  gauge := by rw [A.gauge, neg_zero]
  finiteEnergy := omegaRealBoundedEnergy_neg _ A.finiteEnergy

theorem omegaPinnedRealAdd_potential
    {anchor : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealAdd A B).potential v = A.potential v + B.potential v := rfl

theorem omegaPinnedRealNeg_potential
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealNeg A).potential v = -A.potential v := rfl


theorem omegaPinnedRealAdd_comm_potential
    {anchor : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealAdd A B).potential v =
      (omegaPinnedRealAdd B A).potential v :=
  add_comm _ _

theorem omegaPinnedRealAdd_assoc_potential
    {anchor : OmegaNode TreeN.zero}
    (A B C : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealAdd (omegaPinnedRealAdd A B) C).potential v =
      (omegaPinnedRealAdd A (omegaPinnedRealAdd B C)).potential v :=
  add_assoc _ _ _

theorem omegaPinnedRealAdd_zero_potential
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealAdd A (omegaPinnedRealZero anchor)).potential v =
      A.potential v :=
  add_zero _

theorem omegaPinnedRealAdd_neg_potential
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealAdd A (omegaPinnedRealNeg A)).potential v = 𝟘 :=
  add_neg_cancel _

end Rootless
end LocalStar
