import Rootless_Global.G231BalancedGreenBilinear
import Rootless_Global.G244StateAndProcess
import Rootless_Global.G85AnchoredCutGluing
import Rootless_Global.G732PrimitiveCutMultiplicity
import Rootless_Global.G242GreenFourPointInvariant
import Rootless_Global.G50ComputedTerminalHull
import Rootless_Global.G76AffineResponse
import Rootless_Global.G106IndependentNestedResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem r189Green_edge_drop (a x : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a x) e =
      omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 a +
        -omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 x := by
  by_cases hax : a = x
  · subst x
    have hz : omegaGreenUnitColumn a a = (fun _ => (𝟘 : QStar)) :=
      funext (omegaGreenUnitColumn_self_zero a)
    rw [hz, omegaEdgeDrop_const, add_neg_cancel]
  · let p := omegaComputedConfluentPath a x
    let s := omegaConfluentSeriesSlope p (𝟘 : QStar) 𝟙
    have hs : (natCast (omegaComputedDistance a x) : QStar) * s = -𝟙 := by
      change natCast (omegaConfluentDistance p) *
        omegaConfluentSeriesSlope p (𝟘 : QStar) 𝟙 = -𝟙
      rw [omegaConfluentSeriesSlope_mul_length a x p hax, zero_add]
    have hcol : omegaGreenUnitColumn a x = (fun y =>
        natCast (omegaComputedDistance a x) * omegaConfluentWeightedPotential a x p 𝟘 s y) := by
      funext y
      unfold omegaGreenUnitColumn omegaComputedPairPotential
      rw [ite_eq_right hax, omegaTerminalImpulse_other x a hax, omegaTerminalImpulse_self] <;> rfl
    rw [hcol, omegaStateDrop_scale]
    cases hl : memB e (omegaUpEdges a p.leftLength) with
    | true =>
      have hm := (memB_iff e (omegaUpEdges a p.leftLength)).mp hl
      have ha := omegaUpEdges_child_inCone a p.leftLength e hm
      have hsep := omegaConfluentPath_edges_separate a x p e
        (inL_appL_left (omegaUpEdges x p.rightLength) hm)
      have hx : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x := by
        cases hsep with
        | inl h => exact (h.1 ha).elim
        | inr h => exact h.2
      rw [omegaConfluentWeightedPotential_leftDrop a x p 𝟘 s e hm,
        mul_neg, hs, neg_neg,
        omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 𝟙 a ha,
        omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 𝟙 x hx,
        neg_zero, add_zero]
    | false =>
      have hnl : ¬ InL e (omegaUpEdges a p.leftLength) := by
        intro hm
        have h := (memB_iff e (omegaUpEdges a p.leftLength)).mpr hm
        rw [hl] at h
        cases h
      cases hr : memB e (omegaUpEdges x p.rightLength) with
      | true =>
        have hm := (memB_iff e (omegaUpEdges x p.rightLength)).mp hr
        have hx := omegaUpEdges_child_inCone x p.rightLength e hm
        have hsep := omegaConfluentPath_edges_separate a x p e
          (inL_appL_right (omegaUpEdges a p.leftLength) hm)
        have ha : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) a := by
          cases hsep with
          | inl h => exact h.1
          | inr h => exact (h.2 hx).elim
        rw [omegaConfluentWeightedPotential_rightDrop a x p 𝟘 s e hm, hs,
          omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 𝟙 a ha,
          omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 𝟙 x hx, zero_add]
      | false =>
        have hnr : ¬ InL e (omegaUpEdges x p.rightLength) := by
          intro hm
          have h := (memB_iff e (omegaUpEdges x p.rightLength)).mpr hm
          rw [hr] at h
          cases h
        have hnone : ¬ InL e (appL (omegaUpEdges a p.leftLength) (omegaUpEdges x p.rightLength)) := by
          intro hm
          cases inL_appL_cases _ _ hm with
          | inl h => exact hnl h
          | inr h => exact hnr h
        have hsep : ¬ omegaEdgeSeparatesTerminals e.1 e.2 a x := fun h =>
          hnone ((omegaConfluentPath_edge_iff_separating a x p e).mpr h)
        rw [omegaConfluentWeightedPotential_exteriorDrop a x p 𝟘 s e hnone,
          mul_zero, omegaPrimitiveCutPotential_eq_of_unseparated e 𝟙 a x hsep,
          add_neg_cancel]

theorem r189Green_source_parent_sub_child (a x : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaGreenUnitColumn a e.1 x +
        -omegaGreenUnitColumn a (omegaStep TreeN.zero e.1 e.2) x =
      omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 a +
        -omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 x := by
  rw [omegaGreenUnitColumn_symmetric_unconditional a e.1 x,
    omegaGreenUnitColumn_symmetric_unconditional a (omegaStep TreeN.zero e.1 e.2) x]
  exact r189Green_edge_drop a x e

theorem r189Green_source_child_sub_parent (a x : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaGreenUnitColumn a (omegaStep TreeN.zero e.1 e.2) x +
        -omegaGreenUnitColumn a e.1 x =
      omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 x +
        -omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 a := by
  have h := congrArg (fun z : QStar => -z) (r189Green_source_parent_sub_child a x e)
  rw [LocalStar.neg_sub_eq, LocalStar.neg_sub_eq] at h
  exact h

theorem r189Green_parent_anchor_cut (e : OmegaOrientedEdge TreeN.zero) :
    omegaGreenUnitColumn e.1 (omegaStep TreeN.zero e.1 e.2) =
      omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 := by
  funext x
  have h := r189Green_source_child_sub_parent e.1 x e
  simp only [omegaGreenUnitColumn_self_zero, omegaPrimitiveCutPotential_trace_parent,
    neg_zero, add_zero] at h
  exact h

def r189GreenEdgeProbe (a : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    OmegaNode TreeN.zero → QStar := fun x =>
  omegaGreenUnitColumn a e.1 x + -omegaGreenUnitColumn a (omegaStep TreeN.zero e.1 e.2) x

theorem r189GreenEdgeProbe_drop (a : OmegaNode TreeN.zero)
    (e f : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (r189GreenEdgeProbe a e) f =
      if e = f then 𝟙 else 𝟘 := by
  let I := omegaPrimitiveCutPotential e.1 e.2 (𝟘 : QStar) 𝟙
  have hprobe : r189GreenEdgeProbe a e = (fun x => I a + -I x) := by
    funext x
    exact r189Green_source_parent_sub_child a x e
  have hneg : omegaEdgeDrop TreeN.zero (r189GreenEdgeProbe a e) f =
      -omegaEdgeDrop TreeN.zero I f := by
    rw [hprobe]
    change (I a + -I f.1) + -(I a + -I (omegaStep TreeN.zero f.1 f.2)) =
      -(I f.1 + -I (omegaStep TreeN.zero f.1 f.2))
    rw [LocalStar.neg_sub_eq (I a) (I (omegaStep TreeN.zero f.1 f.2)),
      LocalStar.neg_sub_eq (I f.1) (I (omegaStep TreeN.zero f.1 f.2)),
      add_comm (I a) (-I f.1), add_add_add_comm, add_neg_cancel, add_zero]
    exact add_comm _ _
  rw [hneg]
  by_cases h : e = f
  · subst f
    rw [ite_eq_left rfl]
    change -omegaEdgeDrop TreeN.zero (omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙) e = 𝟙
    obtain ⟨v, c⟩ := e
    rw [omegaPrimitiveCutPotential_drop, zero_add, neg_neg]
  · rw [ite_eq_right h]
    change -omegaEdgeDrop TreeN.zero (omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙) f = 𝟘
    rw [omegaPrimitiveCutPotential_noExterior e.1 e.2 𝟘 𝟙 f (fun he => h he.symm), neg_zero]

theorem r189GreenEdgeProbe_truncation_drop (a anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (e f : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor F (r189GreenEdgeProbe a e)) f =
      advCount F f * (if e = f then 𝟙 else 𝟘) := by
  rw [adv_trunc_drop, r189GreenEdgeProbe_drop]

theorem r189GreenEdgeProbe_reads_count (a anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor F (r189GreenEdgeProbe a e)) e =
      advCount F e := by
  rw [r189GreenEdgeProbe_truncation_drop, ite_eq_left rfl, mul_one]

private theorem r189SubCommonLeft (A B C : QStar) :
    (A + -B) + -(A + -C) = C + -B := by
  rw [LocalStar.neg_sub_eq A C, add_comm A (-B),
    add_add_add_comm, add_neg_cancel, add_zero]
  exact add_comm _ _

private theorem r189GreenFourPointAlgebra (A B C D p q r s : QStar) :
    ((A + B + -(p + p)) + (C + D + -(s + s))) +
      -((A + D + -(r + r)) + (C + B + -(q + q))) =
    -(((p + -q) + -(r + -s)) + ((p + -q) + -(r + -s))) := by
  have hdiag : (A + B) + (C + D) = (A + D) + (C + B) := by
    rw [add_add_add_comm A B C D, add_add_add_comm A D C B, add_comm B D]
  have hdiff : (p + -q) + -(r + -s) = (p + s) + -(r + q) := by
    rw [LocalStar.neg_sub_eq r s, LocalStar.sub_add_sub_comm p q s r, add_comm q r]
  rw [LocalStar.sub_add_sub_comm (A + B) (p + p) (C + D) (s + s),
    LocalStar.sub_add_sub_comm (A + D) (r + r) (C + B) (q + q),
    hdiag, r189SubCommonLeft, add_add_add_comm r r q q,
    add_add_add_comm p p s s, hdiff,
    neg_add ((p + s) + -(r + q)) ((p + s) + -(r + q)),
    LocalStar.neg_sub_eq (p + s) (r + q)]
  exact (LocalStar.sub_add_sub_comm (r + q) (p + s) (r + q) (p + s)).symm

theorem r189GreenFourPoint_primitive_edges (a : OmegaNode TreeN.zero)
    (e f : OmegaOrientedEdge TreeN.zero) :
    omegaGreenFourPointPolarization a e.1 (omegaStep TreeN.zero e.1 e.2)
      f.1 (omegaStep TreeN.zero f.1 f.2) =
      -(𝟙 + 𝟙) * (if e = f then 𝟙 else 𝟘) := by
  let q := omegaStep TreeN.zero e.1 e.2
  let v := omegaStep TreeN.zero f.1 f.2
  have h : omegaGreenFourPointPolarization a e.1 q f.1 v =
      -(omegaEdgeDrop TreeN.zero (r189GreenEdgeProbe a e) f +
        omegaEdgeDrop TreeN.zero (r189GreenEdgeProbe a e) f) := by
    rw [omegaGreenFourPointPolarization_distance,
      omegaGreen_recovers_terminal_distance a e.1 f.1,
      omegaGreen_recovers_terminal_distance a q v,
      omegaGreen_recovers_terminal_distance a e.1 v,
      omegaGreen_recovers_terminal_distance a q f.1]
    exact r189GreenFourPointAlgebra
      (omegaGreenUnitColumn a e.1 e.1) (omegaGreenUnitColumn a f.1 f.1)
      (omegaGreenUnitColumn a q q) (omegaGreenUnitColumn a v v)
      (omegaGreenUnitColumn a e.1 f.1) (omegaGreenUnitColumn a q f.1)
      (omegaGreenUnitColumn a e.1 v) (omegaGreenUnitColumn a q v)
  change omegaGreenFourPointPolarization a e.1 q f.1 v = _
  rw [h, r189GreenEdgeProbe_drop, ← LocalStar.two_mul', neg_mul]

theorem r189Green_edge_drop_zero_iff (a x : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a x) e = 𝟘 ↔
      ¬ omegaEdgeSeparatesTerminals e.1 e.2 a x := by
  constructor
  · intro hz hs
    rw [r189Green_edge_drop] at hz
    cases hs with
    | inl h =>
        rw [omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 𝟙 a h.1,
          omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 𝟙 x h.2, zero_add] at hz
        have hh := congrArg (fun z : QStar => -z) hz
        rw [neg_neg, neg_zero] at hh
        exact LocalStar.one_ne_zero' hh
    | inr h =>
        rw [omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 𝟙 a h.1,
          omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 𝟙 x h.2, neg_zero, add_zero] at hz
        exact LocalStar.one_ne_zero' hz
  · intro hs
    rw [r189Green_edge_drop, omegaPrimitiveCutPotential_eq_of_unseparated e 𝟙 a x hs,
      add_neg_cancel]

def r189GreenHullPotential (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) : OmegaNode TreeN.zero → QStar :=
  fun x => sumL B (fun t => omegaGreenUnitColumn a t x)

theorem r189GreenHullPotential_drop (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (r189GreenHullPotential a B) e =
      sumL B (fun t => omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a t) e) := by
  change sumL B (fun t => omegaGreenUnitColumn a t e.1) +
    -sumL B (fun t => omegaGreenUnitColumn a t (omegaStep TreeN.zero e.1 e.2)) = _
  rw [← sumL_neg, ← sumL_add] <;> rfl

theorem r189GreenHullPotential_signed_count (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (r189GreenHullPotential a B) e =
      sumL B (fun t => omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 a +
        -omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 t) := by
  rw [r189GreenHullPotential_drop]
  apply sumL_congr
  intro t _
  exact r189Green_edge_drop a t e

private theorem r189Green_drop_nonneg_of_anchor_inside (a x : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero)
    (ha : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) a) :
    𝟘 ≤ omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a x) e := by
  letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x) :=
    omegaConeDecidable (omegaStep TreeN.zero e.1 e.2) x
  rw [r189Green_edge_drop, omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 𝟙 a ha]
  by_cases hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x
  · rw [omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 𝟙 x hx, add_neg_cancel]
    exact TOField.le_refl _
  · rw [omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 𝟙 x hx, neg_zero, add_zero]
    exact TOField.zero_le_one

private theorem r189Green_neg_drop_nonneg_of_anchor_outside (a x : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero)
    (ha : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) a) :
    𝟘 ≤ -omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a x) e := by
  letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x) :=
    omegaConeDecidable (omegaStep TreeN.zero e.1 e.2) x
  rw [r189Green_edge_drop, omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 𝟙 a ha]
  by_cases hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x
  · rw [omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 𝟙 x hx, zero_add, neg_neg]
    exact TOField.zero_le_one
  · rw [omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 𝟙 x hx, add_neg_cancel, neg_zero]
    exact TOField.le_refl _

theorem r189GreenHullPotential_support (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (r189GreenHullPotential a B) e ≠ 𝟘 ↔
      InL e (omegaComputedTerminalHullEdges a B) := by
  rw [r189GreenHullPotential_drop]
  constructor
  · intro hn
    cases hm : memB e (omegaComputedTerminalHullEdges a B) with
    | true => exact (memB_iff e _).mp hm
    | false =>
        exfalso
        apply hn
        apply sumL_eq_zero
        intro t ht
        apply (r189Green_edge_drop_zero_iff a t e).mpr
        intro hs
        have h := (omegaComputedTerminalHullEdges_mem_iff_anchor a B e).mpr ⟨t, ht, hs⟩
        have hb := (memB_iff e _).mpr h
        rw [hm] at hb
        cases hb
  · intro he hz
    obtain ⟨t, ht, hs⟩ := (omegaComputedTerminalHullEdges_mem_iff_anchor a B e).mp he
    have hne : omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a t) e ≠ 𝟘 :=
      fun h => (r189Green_edge_drop_zero_iff a t e).mp h hs
    letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) a) :=
      omegaConeDecidable (omegaStep TreeN.zero e.1 e.2) a
    by_cases ha : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) a
    · exact hne (sumL_eq_zero_nonneg (fun x _ =>
        r189Green_drop_nonneg_of_anchor_inside a x e ha) hz t ht)
    · have hneg : sumL B (fun x => -omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a x) e) = 𝟘 := by
        rw [sumL_neg, hz, neg_zero]
      have hh := sumL_eq_zero_nonneg (fun x _ =>
        r189Green_neg_drop_nonneg_of_anchor_outside a x e ha) hneg t ht
      have hh' := congrArg (fun z : QStar => -z) hh
      rw [neg_neg, neg_zero] at hh'
      exact hne hh'

theorem r189GreenUnitColumn_free_on (a t : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (ht : InL t B) :
    ∃ E : QStar, OmegaFiniteFreeResponse B (omegaGreenUnitColumn a t) (omegaGreenUnitColumn a t) E := by
  let U := omegaComputedPairPotential a t (omegaTerminalImpulse t)
  let E := omegaComputedPairEnergy a t (omegaTerminalImpulse t)
  have hsub : ∀ x, InL x [a,t] → InL x B := by
    intro x hx
    cases hx with
    | inl h => subst x; exact ha
    | inr h =>
        cases h with
        | inl h => subst x; exact ht
        | inr h => exact h.elim
  have href : OmegaFiniteFreeResponse B U U E :=
    omegaIndependent_refinesTrace [a,t] B hsub (omegaTerminalImpulse t) U E
      (omegaComputedPair_isFreeResponse a t (omegaTerminalImpulse t))
  have hz := omegaPrimitiveFreeResponse_const B (fun _ => (𝟘 : QStar)) 𝟘 (fun _ _ => rfl)
  have h := omegaFiniteFreeResponse_affine_computedHull a B (fun _ => 𝟘) U
    (fun _ => 𝟘) U 𝟘 E (natCast (omegaComputedDistance a t)) hz href
  have heq : (fun x => (𝟘 : QStar) + natCast (omegaComputedDistance a t) * U x) =
      omegaGreenUnitColumn a t := by
    funext x
    rw [zero_add] <;> rfl
  rw [heq] at h
  exact ⟨_, h⟩

theorem r189GreenHullPotential_free_on (a : OmegaNode TreeN.zero)
    (B S : List (OmegaNode TreeN.zero)) (ha : InL a B)
    (hsub : ∀ t, InL t S → InL t B) :
    ∃ E : QStar, OmegaFiniteFreeResponse B (r189GreenHullPotential a S) (r189GreenHullPotential a S) E := by
  induction S with
  | nil =>
      exact ⟨𝟘, omegaPrimitiveFreeResponse_const B (fun _ => (𝟘 : QStar)) 𝟘 (fun _ _ => rfl)⟩
  | cons t ts ih =>
      obtain ⟨E, hE⟩ := r189GreenUnitColumn_free_on a t B ha (hsub t (Or.inl rfl))
      obtain ⟨D, hD⟩ := ih (fun x hx => hsub x (Or.inr hx))
      have h := omegaFiniteFreeResponse_affine_computedHull a B
        (omegaGreenUnitColumn a t) (r189GreenHullPotential a ts)
        (omegaGreenUnitColumn a t) (r189GreenHullPotential a ts) E D 𝟙 hE hD
      have heq : (fun x => omegaGreenUnitColumn a t x + (𝟙 : QStar) * r189GreenHullPotential a ts x) =
          r189GreenHullPotential a (t :: ts) := by
        funext x
        rw [one_mul] <;> rfl
      rw [heq] at h
      exact ⟨_, h⟩

theorem r189GreenHull_single_freeResponse (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B) :
    ∃ E : QStar,
      OmegaFiniteFreeResponse B (r189GreenHullPotential a B) (r189GreenHullPotential a B) E ∧
      ∀ e : OmegaOrientedEdge TreeN.zero,
        (omegaEdgeDrop TreeN.zero (r189GreenHullPotential a B) e ≠ 𝟘 ↔
          InL e (omegaComputedTerminalHullEdges a B)) := by
  obtain ⟨E, hE⟩ := r189GreenHullPotential_free_on a B B ha (fun _ h => h)
  exact ⟨E, hE, r189GreenHullPotential_support a B⟩

theorem r189GreenHull_all_response_support (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B)
    (e : OmegaOrientedEdge TreeN.zero) :
    (∃ (g U : OmegaNode TreeN.zero → QStar) (E : QStar),
      OmegaFiniteFreeResponse B g U E ∧ omegaEdgeDrop TreeN.zero U e ≠ 𝟘) ↔
      InL e (omegaComputedTerminalHullEdges a B) := by
  constructor
  · intro h
    obtain ⟨g, U, E, hU, hne⟩ := h
    cases hm : memB e (omegaComputedTerminalHullEdges a B) with
    | true => exact (memB_iff e _).mp hm
    | false =>
        have he : ¬ InL e (omegaComputedTerminalHullEdges a B) := by
          intro hmem
          have hb := (memB_iff e _).mpr hmem
          rw [hm] at hb
          cases hb
        exact (hne (omegaFreeResponse_computedHull_exterior_zero a B g U E hU e he)).elim
  · intro he
    obtain ⟨E, hE, hs⟩ := r189GreenHull_single_freeResponse a B ha
    exact ⟨r189GreenHullPotential a B, r189GreenHullPotential a B, E, hE, (hs e).mpr he⟩

end Rootless
end LocalStar
