import Phase3_0212.CL110Flux
import Phase3_0193.GenesisFoilPulledFeedback
-- CL-110 (claim ab445d920dc1466bb9d17ca7894db0e4): accepted candidate file candidates/CL-110/ab445d920dc1466bb9d17ca7894db0e4/CL110Dipole.lean, body verbatim; integrated as native module Phase3_0212.CL110Dipole; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero

def gf110Dipole (a x y : V) (m : QStar) (v : V) : QStar :=
    m * (omegaGreenUnitColumn a x v + -omegaGreenUnitColumn a y v)

theorem gf110_dipole_drop (a x y : V) (m : QStar) (e : E) :
    omegaEdgeDrop TreeN.zero (gf110Dipole a x y m) e =
        m * (omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 y +
            -omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 x) := by
    change omegaEdgeDrop TreeN.zero (fun v =>
        m * (omegaGreenUnitColumn a x v + -omegaGreenUnitColumn a y v)) e = _
    rw [omegaStateDrop_scale]
    have hsub : omegaEdgeDrop TreeN.zero
        (fun v => omegaGreenUnitColumn a x v + -omegaGreenUnitColumn a y v) e =
        omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a x) e +
            -omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a y) e := by
        unfold omegaEdgeDrop omegaOutFlux
        rw [neg_add, neg_add, neg_neg, add_add_add_comm]
    rw [hsub, r189Green_edge_drop a x e, r189Green_edge_drop a y e, neg_add, neg_neg,
        add_add_add_comm, add_neg_cancel, zero_add, add_comm]

theorem gf110_dipole_signed (a x y : V) (m : QStar) (e : E)
    (hx : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x)
    (hy : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) y) :
    omegaEdgeDrop TreeN.zero (gf110Dipole a x y m) e = m := by
    rw [gf110_dipole_drop, omegaPrimitiveCutPotential_inside _ _ _ _ _ hy,
        omegaPrimitiveCutPotential_outside _ _ _ _ _ hx, neg_zero, add_zero, mul_one]

theorem gf110_dipole_signed_reverse (a x y : V) (m : QStar) (e : E)
    (hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x)
    (hy : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) y) :
    omegaEdgeDrop TreeN.zero (gf110Dipole a x y m) e = -m := by
    rw [gf110_dipole_drop, omegaPrimitiveCutPotential_outside _ _ _ _ _ hy,
        omegaPrimitiveCutPotential_inside _ _ _ _ _ hx, zero_add, mul_neg, mul_one]

theorem gf110_dipole_zero_outside (a x y : V) (m : QStar) (e : E)
    (he : ¬ InL e (omegaComputedPairHullEdges x y)) :
    omegaEdgeDrop TreeN.zero (gf110Dipole a x y m) e = 𝟘 := by
    rw [gf110_dipole_drop,
        omegaPrimitiveCutPotential_eq_of_unseparated e 𝟙 x y
            (fun h => he ((omegaComputedPairHullEdges_mem_iff x y e).mpr h)),
        add_neg_cancel, mul_zero]

theorem gf110_dipole_support (a x y : V) (m : QStar) (e : E) (hm : m ≠ 𝟘) :
    omegaEdgeDrop TreeN.zero (gf110Dipole a x y m) e ≠ 𝟘 ↔
        InL e (omegaComputedPairHullEdges x y) := by
    constructor
    · intro hd
      cases hb : memB e (omegaComputedPairHullEdges x y)
      · exact (hd (gf110_dipole_zero_outside a x y m e ((memB_false_iff e _).mp hb))).elim
      · exact (memB_iff e _).mp hb
    · intro he
      cases (omegaComputedPairHullEdges_mem_iff x y e).mp he with
      | inl h => rw [gf110_dipole_signed a x y m e h.1 h.2]; exact hm
      | inr h =>
          rw [gf110_dipole_signed_reverse a x y m e h.1 h.2]
          intro hz
          apply hm
          have hh := congrArg (fun w : QStar => -w) hz
          rw [neg_neg, neg_zero] at hh
          exact hh

def gf110Register (g : FFLateralSite) (b : Bool) : V :=
    (ffDRPRegisterCut g b).root

theorem gf110_reg_incoming_false (g : FFLateralSite) :
    omegaIncoming TreeN.zero (gf110Register g false) = TreeN.succ (TreeN.succ TreeN.zero) := by
    rw [show gf110Register g false =
        omegaStep TreeN.zero g.node (TreeN.succ (TreeN.succ TreeN.zero)) from rfl, omegaIncoming_step]

theorem gf110_reg_incoming_true (g : FFLateralSite) :
    omegaIncoming TreeN.zero (gf110Register g true) =
        TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) := by
    rw [show gf110Register g true = omegaStep TreeN.zero g.node
        (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) from rfl, omegaIncoming_step]

theorem gf110_register_distinct (g : FFLateralSite) :
    gf110Register g false ≠ gf110Register g true := by
    intro he
    have hh := congrArg (omegaIncoming TreeN.zero) he
    rw [gf110_reg_incoming_false, gf110_reg_incoming_true] at hh
    exact (by decide : TreeN.succ (TreeN.succ TreeN.zero) ≠
        TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) hh

theorem gf110_reg_parent_false (g : FFLateralSite) :
    omegaParent TreeN.zero (gf110Register g false) = g.node :=
    omegaParent_step TreeN.zero g.node (TreeN.succ (TreeN.succ TreeN.zero))

theorem gf110_reg_parent_true (g : FFLateralSite) :
    omegaParent TreeN.zero (gf110Register g true) = g.node :=
    omegaParent_step TreeN.zero g.node
        (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))

theorem gf110_register_distance (g : FFLateralSite) :
    omegaComputedDistance (gf110Register g false) (gf110Register g true) =
        TreeN.succ (TreeN.succ TreeN.zero) := by
    let x := gf110Register g false
    let y := gf110Register g true
    let p : OmegaConfluentPath x y :=
        { meet := g.node, leftLength := TreeN.one, rightLength := TreeN.one,
          leftAt := gf110_reg_parent_false g, rightAt := gf110_reg_parent_true g,
          minimal := by
            intro a hax hay
            have left : OmegaInCone TreeN.zero a g.node ∨ x = a :=
                omega_inCone_step_back_or_root _ _ _ _ hax
            have right : OmegaInCone TreeN.zero a g.node ∨ y = a :=
                omega_inCone_step_back_or_root _ _ _ _ hay
            cases left with
            | inl h => exact h
            | inr hx =>
                cases right with
                | inl h => exact h
                | inr hy => exact (gf110_register_distinct g (hx.trans hy.symm)).elim }
    rw [omegaComputedDistance_certificateIndependent _ _ p]
    rfl

private theorem gf110_count_append {α : Type} (L R : List α) :
    countL (appL L R) = countL L + countL R := by
    induction L with
    | nil => rfl
    | cons e L ih =>
        change TreeN.succ (countL (appL L R)) = TreeN.succ (countL L + countL R)
        rw [ih]

private theorem gf110_sum_one {α : Type} (L : List α) :
    sumL L (fun _ => (𝟙 : QStar)) = natCast (countL L) := by
    induction L with
    | nil => rfl
    | cons e L ih =>
        rw [sumL_cons, ih]
        rfl

theorem gf110_dipole_energy (a x y : V) (m : QStar) :
    omegaEnergyOn TreeN.zero (gf110Dipole a x y m) (omegaComputedPairHullEdges x y) =
        (m * m) * natCast (omegaComputedDistance x y) := by
    unfold omegaEnergyOn
    let p := omegaComputedConfluentPath x y
    have hc : countL (omegaComputedPairHullEdges x y) = omegaComputedDistance x y := by
        change countL (appL (omegaUpEdges x p.leftLength) (omegaUpEdges y p.rightLength)) =
            omegaConfluentDistance p
        rw [gf110_count_append, omegaUpEdges_count, omegaUpEdges_count]
        rfl
    rw [← hc, ← gf110_sum_one, ← sumL_mul_left]
    apply sumL_congr
    intro e he
    rw [mul_one]
    unfold omegaEdgeCost
    cases (omegaComputedPairHullEdges_mem_iff x y e).mp he with
    | inl h => rw [gf110_dipole_signed a x y m e h.1 h.2]
    | inr h => rw [gf110_dipole_signed_reverse a x y m e h.1 h.2, neg_mul_neg]

theorem gf110_dipole_energy_on_hull (a x y : V) (m : QStar)
    (F : List E) (hF : NodupL F)
    (hpath : ∀ e, InL e (omegaComputedPairHullEdges x y) → InL e F) :
    omegaEnergyOn TreeN.zero (gf110Dipole a x y m) F =
        (m * m) * natCast (omegaComputedDistance x y) := by
    rw [← gf110_dipole_energy a x y m]
    unfold omegaEnergyOn
    symm
    apply sumL_sub_carrier (omegaConfluentPath_edges_nodup x y (omegaComputedConfluentPath x y)) hF hpath
    intro e _ he
    unfold omegaEdgeCost
    rw [gf110_dipole_zero_outside a x y m e he, zero_mul]

theorem gf110_register_dipole_energy (a : V) (g : FFLateralSite) (m : QStar) :
    let x := gf110Register g false
    let y := gf110Register g true
    omegaEnergyOn TreeN.zero (gf110Dipole a x y m) (omegaComputedPairHullEdges x y) =
        (m * m) * (𝟙 + 𝟙) := by
    dsimp only
    rw [gf110_dipole_energy, gf110_register_distance]
    rfl

theorem gf110_coincident_energy (a x y : V) (m : QStar) (n : TreeN) :
    omegaEnergyOn TreeN.zero (gf110Dipole a x y (natCast n * m)) (omegaComputedPairHullEdges x y) =
        ((natCast n : QStar) * natCast n) *
            omegaEnergyOn TreeN.zero (gf110Dipole a x y m) (omegaComputedPairHullEdges x y) := by
    rw [gf110_dipole_energy, gf110_dipole_energy, ← mul_assoc ((natCast n : QStar) * natCast n)]
    have h : (natCast n * m) * (natCast n * m) =
        ((natCast n : QStar) * natCast n) * (m * m) := by
        rw [mul_assoc, ← mul_assoc m, mul_comm m (natCast n), mul_assoc, ← mul_assoc]
    rw [h]

theorem gf110_opposite_cancel (a x y : V) (m : QStar) (v : V) :
    gf110Dipole a x y m v + gf110Dipole a x y (-m) v = 𝟘 := by
    unfold gf110Dipole
    rw [neg_mul, add_neg_cancel]

theorem gf110_cross_signed (a x y z t : V) (m k : QStar) (F : List E) :
    sumL F (fun e => omegaEdgeDrop TreeN.zero (gf110Dipole a x y m) e *
        omegaEdgeDrop TreeN.zero (gf110Dipole a z t k) e) =
        (m * k) * sumL F (fun e =>
            (omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 y + -omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 x) *
            (omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 t + -omegaPrimitiveCutPotential e.1 e.2 𝟘 𝟙 z)) := by
    rw [← sumL_mul_left]
    apply sumL_congr
    intro e _
    rw [gf110_dipole_drop, gf110_dipole_drop]
    exact mul_mul_mul_comm _ _ _ _

theorem gf110_cross_disjoint (a x y z t : V) (m k : QStar) (F : List E)
    (h : ∀ e, InL e (omegaComputedPairHullEdges x y) →
        ¬ InL e (omegaComputedPairHullEdges z t)) :
    sumL F (fun e => omegaEdgeDrop TreeN.zero (gf110Dipole a x y m) e *
        omegaEdgeDrop TreeN.zero (gf110Dipole a z t k) e) = 𝟘 := by
    apply sumL_eq_zero
    intro e _
    cases hb : memB e (omegaComputedPairHullEdges x y)
    · rw [gf110_dipole_zero_outside a x y m e ((memB_false_iff e _).mp hb), zero_mul]
    · rw [gf110_dipole_zero_outside a z t k e (h e ((memB_iff e _).mp hb)), mul_zero]

theorem gf110_disjoint_energy_add (a x y z t : V) (m k : QStar) (F : List E)
    (h : ∀ e, InL e (omegaComputedPairHullEdges x y) →
        ¬ InL e (omegaComputedPairHullEdges z t)) :
    omegaEnergyOn TreeN.zero (fun v => gf110Dipole a x y m v + gf110Dipole a z t k v) F =
        omegaEnergyOn TreeN.zero (gf110Dipole a x y m) F +
        omegaEnergyOn TreeN.zero (gf110Dipole a z t k) F := by
    have hc : omegaFiniteCrossEnergy TreeN.zero F
        (gf110Dipole a x y m) (gf110Dipole a z t k) = 𝟘 :=
        gf110_cross_disjoint a x y z t m k F h
    calc
        _ = omegaEnergyOn TreeN.zero
            (fun v => gf110Dipole a x y m v + 𝟙 * gf110Dipole a z t k v) F := by
                simp only [one_mul]
        _ = _ := by
            rw [omegaEnergyOn_add_scaled, hc, mul_zero, add_zero, one_mul, one_mul]

end LocalStar.Rootless
