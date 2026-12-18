import Rootless_Global.G734GreenOverlapAndDtNInverse
import Rootless_Global.G232FiniteEdgeIntegral
-- CL-110 (claim ab445d920dc1466bb9d17ca7894db0e4): accepted candidate file candidates/CL-110/ab445d920dc1466bb9d17ca7894db0e4/CL110Flux.lean, body verbatim; integrated as native module Phase3_0212.CL110Flux.

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero

def gf110Incidence (a : V) (e : E) (x : V) : QStar :=
    if memB e (omegaComputedPairHullEdges a x) then 𝟙 else 𝟘

def gf110Flux (a : V) (xs : List V) (q : V → QStar) (e : E) : QStar :=
    sumL xs (fun x => q x * gf110Incidence a e x)

private theorem gf110_count_sum {α : Type} (p : α → Bool) (L : List α) :
    sumL L (fun e => if p e then (𝟙 : QStar) else 𝟘) = natCast (countP p L) := by
    induction L with
    | nil => rfl
    | cons e L ih =>
        rw [sumL_cons]
        cases hb : p e
        · rw [countP, hb]
          change (𝟘 : QStar) + sumL L _ = natCast (countP p L)
          rw [zero_add, ih]
        · rw [countP, hb]
          change (𝟙 : QStar) + sumL L _ = natCast (TreeN.succ (countP p L))
          rw [ih]
          rfl

theorem gf110_column_flux (a x y : V) (F : List E) (hF : NodupL F)
    (hy : ∀ e, InL e (omegaComputedPairHullEdges a y) → InL e F) :
    omegaGreenUnitColumn a x y = sumL F (fun e => gf110Incidence a e x * gf110Incidence a e y) := by
    rw [r190Green_common_edge_count]
    unfold r190CommonAnchorEdges
    rw [← gf110_count_sum]
    calc
        _ = sumL (omegaComputedPairHullEdges a y)
            (fun e => gf110Incidence a e x * gf110Incidence a e y) := by
                apply sumL_congr
                intro e he
                unfold gf110Incidence
                rw [(memB_iff e _).mpr he]
                change _ = _ * (𝟙 : QStar)
                rw [mul_one]
        _ = _ := sumL_sub_carrier (omegaConfluentPath_edges_nodup a y (omegaComputedConfluentPath a y))
            hF hy (fun e _ he => by
                unfold gf110Incidence
                rw [(memB_false_iff e (omegaComputedPairHullEdges a y)).mpr he]
                change _ * (𝟘 : QStar) = 𝟘
                rw [mul_zero])

theorem gf110_pairing_flux (a : V) (xs ys : List V) (q r : V → QStar)
    (F : List E) (hF : NodupL F)
    (hy : ∀ y, InL y ys → ∀ e, InL e (omegaComputedPairHullEdges a y) → InL e F) :
    omegaGreenBalancedPairing a xs ys q r =
        sumL F (fun e => gf110Flux a xs q e * gf110Flux a ys r e) := by
    unfold omegaGreenBalancedPairing gf110Flux
    calc
        _ = sumL xs (fun x => sumL ys (fun y =>
            sumL F (fun e => (q x * gf110Incidence a e x) * (r y * gf110Incidence a e y)))) := by
                apply sumL_congr
                intro x _
                rw [← sumL_mul_left]
                apply sumL_congr
                intro y hym
                rw [gf110_column_flux a x y F hF (hy y hym), ← sumL_mul_left, ← sumL_mul_left]
                apply sumL_congr
                intro e _
                rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
                have hmid : q x * r y * gf110Incidence a e x =
                    q x * gf110Incidence a e x * r y := by
                    rw [mul_assoc, mul_comm (r y) (gf110Incidence a e x), ← mul_assoc]
                rw [hmid]
        _ = sumL xs (fun x => sumL F (fun e =>
            sumL ys (fun y => (q x * gf110Incidence a e x) * (r y * gf110Incidence a e y)))) := by
                apply sumL_congr
                intro x _
                exact sumL_swap ys F _
        _ = sumL F (fun e => sumL xs (fun x =>
            sumL ys (fun y => (q x * gf110Incidence a e x) * (r y * gf110Incidence a e y)))) :=
                sumL_swap xs F _
        _ = _ := by
            apply sumL_congr
            intro e _
            rw [← sumL_mul_right]
            apply sumL_congr
            intro x _
            rw [sumL_mul_left]

theorem gf110_pairing_actual_hull (a : V) (xs ys : List V) (q r : V → QStar) :
    omegaGreenBalancedPairing a xs ys q r =
        sumL (omegaComputedTerminalHullEdges a (appL xs ys))
            (fun e => gf110Flux a xs q e * gf110Flux a ys r e) := by
    apply gf110_pairing_flux a xs ys q r _ (omegaComputedTerminalHullEdges_nodup _ _)
    intro y hy e he
    exact (omegaComputedTerminalHullEdges_mem_iff_anchor _ _ _).mpr
        ⟨y, inL_appL_right xs hy, (omegaComputedPairHullEdges_mem_iff _ _ _).mp he⟩

def gf110Orientation (a : V) (e : E) : QStar :=
    letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) a) :=
        omegaConeDecidable _ _
    if OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) a then 𝟙 else -𝟙

theorem gf110_orientation_square (a : V) (e : E) :
    gf110Orientation a e * gf110Orientation a e = 𝟙 := by
    unfold gf110Orientation
    split
    · exact one_mul _
    · rw [neg_mul_neg, one_mul]

theorem gf110_column_drop (a x : V) (e : E) :
    omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a x) e =
        gf110Orientation a e * gf110Incidence a e x := by
    cases hb : memB e (omegaComputedPairHullEdges a x)
    · have hnot : ¬ omegaEdgeSeparatesTerminals e.1 e.2 a x :=
          fun h => ((memB_false_iff e _).mp hb) ((omegaComputedPairHullEdges_mem_iff a x e).mpr h)
      rw [(r189Green_edge_drop_zero_iff a x e).mpr hnot, gf110Incidence, hb]
      exact (mul_zero _).symm
    · have hsep := (omegaComputedPairHullEdges_mem_iff a x e).mp ((memB_iff e _).mp hb)
      rw [gf110Incidence, hb]
      change _ = gf110Orientation a e * 𝟙
      rw [mul_one, gf110Orientation, r189Green_edge_drop]
      cases hsep with
      | inl h =>
          rw [ite_eq_right h.1, omegaPrimitiveCutPotential_outside _ _ _ _ _ h.1,
              omegaPrimitiveCutPotential_inside _ _ _ _ _ h.2, zero_add]
      | inr h =>
          rw [ite_eq_left h.1, omegaPrimitiveCutPotential_inside _ _ _ _ _ h.1,
              omegaPrimitiveCutPotential_outside _ _ _ _ _ h.2, neg_zero, add_zero]

theorem gf110_weighted_drop (a : V) (xs : List V) (q : V → QStar) (e : E) :
    omegaEdgeDrop TreeN.zero (omegaGreenWeightedPotential a xs q) e =
        gf110Orientation a e * gf110Flux a xs q e := by
    unfold omegaEdgeDrop omegaOutFlux omegaGreenWeightedPotential gf110Flux
    rw [← sumL_neg, ← sumL_add, ← sumL_mul_left]
    apply sumL_congr
    intro x _
    rw [← mul_neg, ← left_distrib]
    change q x * omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a x) e = _
    rw [gf110_column_drop, ← mul_assoc, mul_comm (q x) (gf110Orientation a e), mul_assoc]

theorem gf110_pairing_actual_cross (a : V) (xs ys : List V) (q r : V → QStar) :
    omegaGreenBalancedPairing a xs ys q r =
        omegaFiniteCrossEnergy TreeN.zero (omegaComputedTerminalHullEdges a (appL xs ys))
            (omegaGreenWeightedPotential a xs q) (omegaGreenWeightedPotential a ys r) := by
    rw [gf110_pairing_actual_hull]
    unfold omegaFiniteCrossEnergy
    apply sumL_congr
    intro e _
    rw [gf110_weighted_drop, gf110_weighted_drop, mul_mul_mul_comm,
        gf110_orientation_square, one_mul]

end LocalStar.Rootless
