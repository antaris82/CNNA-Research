import Rootless_Global.G17SiblingFreeResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- The potential uniqueness argument below uses global primitive edges only.
-- It does not import the chart-based uniqueness theorem from G0j13.

theorem omegaFiniteFreeResponse_finiteSiblings_energy_unique
    (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E) :
    E = omegaSiblingMeanEnergy v cs g := by
  have hC := omegaFiniteFreeResponse_finiteSiblings v cs hcs hne g
  exact TOField.le_antisymm
    (hU.2.2 _ _ hC.1 hC.2.1)
    (hC.2.2 U E hU.1 hU.2.1)

theorem omegaFiniteFreeResponse_finiteSiblings_center_unique
    (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E) :
    U v = omegaSiblingMean v cs g := by
  have henergy := omegaFiniteFreeResponse_finiteSiblings_energy_unique
    v cs hcs hne g U E hU
  have hlower := omegaSiblingEnergy_lower_bound v cs hcs
    (fun c => g (omegaStep TreeN.zero v c)) U E hU.2.1
    (fun c hc => hU.1 _ (inL_mapL (fun d => omegaStep TreeN.zero v d) hc))
  have hopt : sumL cs (fun c =>
      (U v + -g (omegaStep TreeN.zero v c)) *
        (U v + -g (omegaStep TreeN.zero v c))) ≤
      sumL cs (fun c =>
        (omegaSiblingMean v cs g + -g (omegaStep TreeN.zero v c)) *
          (omegaSiblingMean v cs g + -g (omegaStep TreeN.zero v c))) := by
    exact TOField.le_trans hlower (TOField.le_of_eq henergy)
  exact omegaFiniteMean_unique cs hne
    (fun c => g (omegaStep TreeN.zero v c)) (U v) hopt

theorem omegaFiniteFreeResponse_finiteSiblings_exterior_drop
    (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (omegaSiblingEdges v cs)) :
    omegaEdgeDrop TreeN.zero U e = 𝟘 := by
  have hcenter := omegaFiniteFreeResponse_finiteSiblings_center_unique
    v cs hcs hne g U E hU
  have henergy := omegaFiniteFreeResponse_finiteSiblings_energy_unique
    v cs hcs hne g U E hU
  have hinside : omegaEnergyOn TreeN.zero U (omegaSiblingEdges v cs) =
      omegaSiblingMeanEnergy v cs g := by
    unfold omegaEnergyOn omegaSiblingEdges
    rw [omegaSiblingSumMap]
    apply sumL_congr
    intro c hc
    unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
    simp only [hcenter, hU.1 _
      (inL_mapL (fun d => omegaStep TreeN.zero v d) hc)]
  have hlist : NodupL (e :: omegaSiblingEdges v cs) :=
    ⟨he, omegaSiblingEdges_nodup v cs hcs⟩
  have hbound := hU.2.1 (e :: omegaSiblingEdges v cs) hlist
  change omegaEdgeCost TreeN.zero U e +
    omegaEnergyOn TreeN.zero U (omegaSiblingEdges v cs) ≤ E at hbound
  rw [hinside, henergy] at hbound
  have hcostLe : omegaEdgeCost TreeN.zero U e ≤ 𝟘 := by
    have hh := add_le_add_right (-(omegaSiblingMeanEnergy v cs g)) hbound
    rw [add_assoc, add_neg_cancel, add_zero] at hh
    exact hh
  have hcostZero : omegaEdgeCost TreeN.zero U e = 𝟘 :=
    TOField.le_antisymm hcostLe (mul_self_nonneg _)
  unfold omegaEdgeCost at hcostZero
  exact eq_zero_of_mul_self_eq_zero hcostZero

theorem omegaFiniteFreeResponse_finiteSiblings_unique
    (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E) :
    U = omegaSiblingMeanPotential v cs g ∧
      E = omegaSiblingMeanEnergy v cs g := by
  let C := omegaSiblingMeanPotential v cs g
  have hcenter := omegaFiniteFreeResponse_finiteSiblings_center_unique
    v cs hcs hne g U E hU
  have hcenterC : C v = omegaSiblingMean v cs g :=
    omegaSiblingFinitePotential_parent v cs
      (fun c => g (omegaStep TreeN.zero v c)) (omegaSiblingMean v cs g)
  have hdrop : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaEdgeDrop TreeN.zero U e = omegaEdgeDrop TreeN.zero C e := by
    intro e
    cases hb : memB e (omegaSiblingEdges v cs) with
    | true =>
      have he : InL e (omegaSiblingEdges v cs) :=
        (memB_iff e (omegaSiblingEdges v cs)).mp hb
      obtain ⟨c, hc, hcEq⟩ := inL_mapL_inv he
      rw [hcEq]
      change U v + -U (omegaStep TreeN.zero v c) =
        C v + -C (omegaStep TreeN.zero v c)
      rw [hcenter, hU.1 _ (inL_mapL (fun d => omegaStep TreeN.zero v d) hc),
        hcenterC]
      exact congrArg (fun t : QStar => omegaSiblingMean v cs g + -t)
        (omegaSiblingMeanPotential_terminal v cs hcs g _
          (inL_mapL (fun d => omegaStep TreeN.zero v d) hc)).symm
    | false =>
      have he : ¬ InL e (omegaSiblingEdges v cs) := fun h => by
        rw [(memB_iff e (omegaSiblingEdges v cs)).mpr h] at hb
        exact Bool.noConfusion hb
      rw [omegaFiniteFreeResponse_finiteSiblings_exterior_drop v cs hcs hne g U E hU e he]
      exact (omegaSiblingFinitePotential_noExterior v cs
          (fun c => g (omegaStep TreeN.zero v c))
          (omegaSiblingMean v cs g) e he).symm
  constructor
  · funext w
    have hcompat : ∀ {x y : OmegaNode TreeN.zero}, OmegaReach TreeN.zero x y →
        (U x = C x ↔ U y = C y) := by
      intro x y h
      induction h with
      | refl x => exact Iff.rfl
      | forward x d =>
        have hd := hdrop (x, d)
        change U x + -U (omegaStep TreeN.zero x d) =
          C x + -C (omegaStep TreeN.zero x d) at hd
        constructor
        · intro hx
          rw [hx] at hd
          have hn : -U (omegaStep TreeN.zero x d) =
              -C (omegaStep TreeN.zero x d) := CRing.add_left_cancel hd
          have hn' := congrArg (fun q : QStar => -q) hn
          rw [neg_neg, neg_neg] at hn'
          exact hn'
        · intro hx
          rw [hx] at hd
          exact CRing.add_right_cancel hd
      | reverse _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (hcompat (omega_primitive_connected v w)).mp
      (hcenter.trans hcenterC.symm)
  · exact omegaFiniteFreeResponse_finiteSiblings_energy_unique v cs hcs hne g U E hU

end Rootless
end LocalStar
