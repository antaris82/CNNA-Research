import Phase3_0089.SectorProjectionEndpoint
import Rootless_Global.G749PinnedGradientGaugeEquivalence

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
variable (flag : OmegaOrientedEdge TreeN.zero → Bool)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "coord" => r164EdgeCoord p

def p3cmMaskedDrop (U : OmegaPinnedRealEnergyCarrier p) (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  match flag e with
  | true => omegaRealEdgeDrop U.potential e
  | false => 𝟘

private theorem maskedSquareLe (U : OmegaPinnedRealEnergyCarrier p) (e : OmegaOrientedEdge TreeN.zero) :
    p3cmMaskedDrop p flag U e * p3cmMaskedDrop p flag U e ≤ omegaRealEdgeCost U.potential e := by
  unfold p3cmMaskedDrop omegaRealEdgeCost
  cases h : flag e with
  | true => exact TreeR.le_refl _
  | false =>
    change (𝟘 : TreeR QStar) * 𝟘 ≤ _
    rw [zero_mul]
    exact omegaReal_square_nonneg _

private theorem maskedBound (U : OmegaPinnedRealEnergyCarrier p) : r28SquareBound (p3cmMaskedDrop p flag U) := by
  obtain ⟨M,hM⟩ := U.finiteEnergy
  exact ⟨M,fun fs hf => TreeR.le_trans (SComplex.sumRL_le fs (fun e _ => maskedSquareLe p flag U e)) (hM fs hf)⟩

def p3cmMaskPotential (U : OmegaPinnedRealEnergyCarrier p) : OmegaPinnedRealEnergyCarrier p :=
  r28PinnedIntegral p (p3cmMaskedDrop p flag U) (maskedBound p flag U)

theorem p3cm_mask_potential_drop (U : OmegaPinnedRealEnergyCarrier p) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (p3cmMaskPotential p flag U).potential e = p3cmMaskedDrop p flag U e :=
  r28PinnedIntegral_edge p _ _ e

private theorem maskedCostLe (U : OmegaPinnedRealEnergyCarrier p) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (p3cmMaskPotential p flag U).potential e ≤ omegaRealEdgeCost U.potential e := by
  unfold omegaRealEdgeCost
  rw [p3cm_mask_potential_drop]
  exact maskedSquareLe p flag U e

def p3cmMaskData (U : OmegaPinnedRealEnergyCarrier p) (data : OmegaPrimitiveTruncationData p U.potential) :
    OmegaPrimitiveTruncationData p (p3cmMaskPotential p flag U).potential where
  cuts := data.cuts
  nodup := data.nodup
  tail := by
    intro n fs hf
    refine TreeR.le_trans (SComplex.sumRL_le (g := omegaRealPrimitiveExteriorCost U.potential (data.cuts n)) fs (fun e _ => ?_)) (data.tail n fs hf)
    unfold omegaRealPrimitiveExteriorCost
    cases h : memB e (data.cuts n) with
    | true => exact TreeR.le_refl _
    | false => exact maskedCostLe p flag U e
  anchorName := constSeq 𝟘
  anchorValue := by
    change TreeR.ofQ (𝟘 : QStar) = (p3cmMaskPotential p flag U).potential p
    rw [TreeR.ofQ_zero,(p3cmMaskPotential p flag U).gauge]
  edgeNames := fun n e => match flag e with
    | true => data.edgeNames n e
    | false => constSeq 𝟘
  edgeValues := by
    intro n e he
    rw [p3cm_mask_potential_drop]
    unfold p3cmMaskedDrop
    cases h : flag e with
    | true => exact data.edgeValues n e he
    | false => exact TreeR.ofQ_zero

def p3cmNamedMask (A : OmegaHaarNamedEnergyCauchy p) : H :=
  omegaHaarNamedEnergy_class p (omegaHaarTruncationNamedSequence p (p3cmMaskPotential p flag (omegaHaarNamedEnergyLimit p A))
    (p3cmMaskData p flag (omegaHaarNamedEnergyLimit p A) (omegaHaarNamedEnergyLimit_truncation p A)))

theorem p3cm_named_mask_pinned (A : OmegaHaarNamedEnergyCauchy p) :
    omegaHaarNamedEnergyCompletion_pinned p (p3cmNamedMask p flag A) = p3cmMaskPotential p flag (omegaHaarNamedEnergyLimit p A) :=
  omegaHaarTruncationNamedSequence_limit p _ _

def p3cmEdgeMask : H → H := Quotient.lift (p3cmNamedMask p flag) (by
  intro A B h
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [p3cm_named_mask_pinned,p3cm_named_mask_pinned,(omegaHaarNamedEnergyEquivalent_iff_limit p A B).mp h])

theorem p3cm_edge_mask_coord (X : H) (e : OmegaOrientedEdge TreeN.zero) :
    coord (p3cmEdgeMask p flag X) e = match flag e with
    | true => coord X e
    | false => 𝟘 := by
  induction X using Quotient.ind with
  | _ A =>
    change coord (p3cmNamedMask p flag A) e = match flag e with
      | true => coord (omegaHaarNamedEnergy_class p A) e
      | false => 𝟘
    rw [r164EdgeCoord_drop p (p3cmNamedMask p flag A) e,p3cm_named_mask_pinned,p3cm_mask_potential_drop]
    unfold p3cmMaskedDrop
    cases h : flag e with
    | true => exact (r164EdgeCoord_drop p (omegaHaarNamedEnergy_class p A) e).symm
    | false => rfl

theorem p3cm_edge_mask_fixed (X : H) (hx : ∀ e, flag e = false → coord X e = 𝟘) : p3cmEdgeMask p flag X = X := by
  apply r164EdgeCoord_ext p
  intro e
  rw [p3cm_edge_mask_coord]
  cases h : flag e with
  | true => rfl
  | false => exact (hx e h).symm

theorem p3cm_edge_mask_idem (X : H) : p3cmEdgeMask p flag (p3cmEdgeMask p flag X) = p3cmEdgeMask p flag X := by
  apply p3cm_edge_mask_fixed
  intro e he
  rw [p3cm_edge_mask_coord,he]

theorem p3cm_edge_mask_selfAdjoint : R165SelfAdjoint p (p3cmEdgeMask p flag) := by
  intro X Y
  have h := omegaHaarCompletion_pair_converges p (p3cmEdgeMask p flag X) Y
  have he : (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n)
      (omegaHaarNamedEnergyCompletion_pinned p (p3cmEdgeMask p flag X)).potential
      (omegaHaarNamedEnergyCompletion_pinned p Y).potential) =
      (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n)
      (omegaHaarNamedEnergyCompletion_pinned p X).potential
      (omegaHaarNamedEnergyCompletion_pinned p (p3cmEdgeMask p flag Y)).potential) := by
    funext n
    unfold omegaRealPrimitiveCross
    apply SComplex.sumRL_congr
    intro e _
    rw [← r164EdgeCoord_drop p (p3cmEdgeMask p flag X) e,← r164EdgeCoord_drop p Y e,
      ← r164EdgeCoord_drop p X e,← r164EdgeCoord_drop p (p3cmEdgeMask p flag Y) e,
      p3cm_edge_mask_coord p flag X e,p3cm_edge_mask_coord p flag Y e]
    cases hh : flag e with
    | true => rfl
    | false =>
      change (𝟘 : TreeR QStar) * coord Y e = coord X e * 𝟘
      rw [zero_mul,mul_zero]
  rw [he] at h
  exact TreeR.limit_unique h (omegaHaarCompletion_pair_converges p X (p3cmEdgeMask p flag Y))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cmMaskedDrop
#print axioms LocalStar.Rootless.p3cmMaskPotential
#print axioms LocalStar.Rootless.p3cm_mask_potential_drop
#print axioms LocalStar.Rootless.p3cmMaskData
#print axioms LocalStar.Rootless.p3cmNamedMask
#print axioms LocalStar.Rootless.p3cm_named_mask_pinned
#print axioms LocalStar.Rootless.p3cmEdgeMask
#print axioms LocalStar.Rootless.p3cm_edge_mask_coord
#print axioms LocalStar.Rootless.p3cm_edge_mask_fixed
#print axioms LocalStar.Rootless.p3cm_edge_mask_idem
#print axioms LocalStar.Rootless.p3cm_edge_mask_selfAdjoint
